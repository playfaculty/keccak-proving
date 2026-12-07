from pathlib import Path
import sys,json
K=int(sys.argv[1]);data=json.loads(Path(f'desc{K}.json').read_text());w=data['witnesses'];N=len(w)
def emit(file,text):Path(file+'.lean').write_text(text)
def intro(imp):return '\n'.join('import '+i for i in imp)+'\n\nnamespace FrontierCensus.C'+str(K)+'\nopen CountProfiles\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n\n'
end=f'\nend FrontierCensus.C{K}\n'
names=[]
for j in range(0,N,100):
    name=f'W{K}B{j//100}';names.append(name);out=intro(['FrontierCheck'])
    for i,entry in enumerate(w[j:j+100],j):
        rule,n,*args=entry
        reason=('(.'+rule+' '+' '.join(map(str,args))+')') if args else '.cut'
        out+=f'def w{i} : Barrier {K} := checked {K} {n} {reason} (by decide +kernel)\n'
    emit(name,out+end)
s=intro(names)
s+='private def catalogue : Array (Barrier '+str(K)+') := #[\n'
s+=',\n'.join(','.join('w'+str(i) for i in range(j,min(j+20,N))) for j in range(0,N,20))+']\n'
s+=f'def barrier (i : Fin {N}) : Barrier {K} := catalogue[i.val]\n'
s+=f'def code (i : Fin {N}) : ℕ := (barrier i).code\n'
def vec(x):return '!['+','.join(map(str,x))+']'
s+=f'def lower : Row := fun _ => 0\ndef upper : Row := {vec(data["upper"])}\n'
s+=f'theorem bounds {{x : Row}} (a : Admissible {K} x) : Fits x upper := by\n'
for i,ix in data['pure'].items():
    i=int(i);v=data['upper'][i];n=w[ix][1]
    s+=f'  have h{i} : x {i} ≤ {v} := by\n    by_contra! h\n    apply w{ix}.exclude a\n    intro j\n    fin_cases j\n'
    for j in range(13):
        s+=f'    · '+(f'exact (show {v+1} ≤ x {i} by omega)' if j==i else 'exact Nat.zero_le _')+'\n'
s+='  intro j\n  fin_cases j\n'
for j in range(13):
    tac='exact a.cubes' if j==0 else 'exact a.quints' if j==1 else 'exact Nat.le_of_eq (a.top rfl)' if K==47 and j==12 else f'exact h{j}'
    s+=f'  · {tac}\n'
emit(f'W{K}Data',s+end)
t=data['tree'];pieces=[];nn=0
def leaves(x):return 1 if isinstance(x,str) else leaves(x[2])+leaves(x[3])
def term(x):
    if isinstance(x,str):
        if x=='s':return '.skip'
        if x.startswith('r'): return '(.row '+('true' if x=='r1' else 'false')+')'
        return '(.bad '+x[1:]+')'
    return '(.branch '+str(x[0])+' '+str(x[1])+' '+term(x[2])+' '+term(x[3])+')'
def pack(x,lo,hi):
    global nn
    ix=nn;nn+=1; nm=f'box{ix}';n=leaves(x)
    if n<=30:
        body=term(x);pr='by decide +kernel'
    else:
        j,v,l,r=x;a=pack(l,lo,f'(put {hi} {j} {v-1})');b=pack(r,f'(put {lo} {j} {v})',hi)
        body=f'.branch {j} {v} {a} {b}';pr=f'Bool.and_eq_true_iff.mpr ⟨{a}_valid,{b}_valid⟩'
    pieces.append(f'private def {nm} : Box {N} := {body}\nprivate theorem {nm}_valid : {nm}.check {K} code {lo} {hi}=true := {pr}\n')
    return nm
root=pack(t,'lower','upper')
s=intro([f'W{K}Data'])+'\n'.join(pieces)
s+=f'\ntheorem exhaustive {{x : Row}} (a : Admissible {K} x) : Result {K} x :=\n  {root}.sound a code (fun i => (barrier i).exclude a) lower upper {root}_valid (fun _ => Nat.zero_le _) (bounds a)\n'
s+='\n#print axioms exhaustive\n'
emit(f'W{K}Boxes',s+end)
print(K,N,len(pieces),len(s))
