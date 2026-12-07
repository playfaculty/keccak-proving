"""Find covering boxes and concrete arithmetic counterwitnesses. Lean checks each leaf."""
from functools import lru_cache
import json,sys
from pathlib import Path
K=int(sys.argv[1]); assert K in (47,48)
D=2*K-14; N=13
W=tuple(range(3,29,2)); L=tuple(range(1,14));Q=tuple(range(2,15))
S=tuple(t-(i in(0,2)) for i,t in enumerate(Q))
ZERO=(0,)*N
U=(5,10,12,6,4,3,2,2,1,1,1,1,0) if K==47 else (5,10,12,7,4,3,2,2,2,1,1,1,1)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def put(a,i,x):return a[:i]+(x,)+a[i+1:]
def word(x):return sum(n<<(4*i) for i,n in enumerate(x))
@lru_cache(None)
def witness(x):
    w=dot(x,W);h=dot(x,Q);s=K-h;t=D-w
    if (h<K if t<=0 else s>t or 5*s>3*t+8 or (w and 2*s>t+13) or (s<=33 and 2*s>t+12)):
        return ('cut',word(x))
    for r in range(1,min(8,dot(x,L)-D+K)+1):
        ns=(1<<r)-1
        z=tuple((1<<max(0,r-a))-1 for a in L)
        if sum(n*a*b for n,a,b in zip(x,W,z))>ns*max(0,w-D-1):return ('weighted',word(x),r)
        for j in range(min(r-1,13)):
            if not x[j]:continue
            sub=tuple((min(n,1) if i==j and w>D+2*W[j] else n) if
                (i==j or i>j and D+W[j]+W[i]>=w) and z[i] else 0 for i,n in enumerate(x))
            if dot(sub,z)>ns:return ('pair',word(x),word(sub),r)
        sub=tuple(n if w<=D+1+a and b else 0 for n,a,b in zip(x,W,z))
        M=max((zi for ni,zi in zip(sub,z) if ni),default=0)
        if dot(sub,z)>2**(r-1)+M:return ('lift',word(x),word(sub),r,M)
@lru_cache(None)
def obstacle(x):
    # Try the current box corner, and smaller rows for reuse of obstructions.
    for j in reversed(range(N)):
        if x[j]:
            wit=obstacle(put(x,j,x[j]-1))
            if wit:return wit
    return witness(x)
def trivial(lo,hi):
    return lo[0]+lo[1]>11 or 11+dot(hi,L)+(hi[12] if lo[1]<10 else 0)<K or 6+dot(hi,S)<K
def isendpoint(x):
    return K==48 and x[:4] in ((1,4,8,1),(0,5,9,0)) and not any(x[4:])
@lru_cache(None)
def end(lo,hi):
    if trivial(lo,hi):return ('skip',)
    b=obstacle(lo)
    if b:return b
    if lo==hi:
        assert isendpoint(lo),(lo,hi)
        return ('row',int(lo[0]==0))
wits=[];lookup={};nodes=0
def register(x):
    if x not in lookup:
        lookup[x]=len(wits);wits.append(x)
    return lookup[x]
def tree(lo,hi):
    global nodes
    nodes+=1
    e=end(lo,hi)
    if e:
        if e[0]=='skip':return 's'
        if e[0]=='row':return 'r'+str(e[1])
        return 'w'+str(register(e))
    j=max(i for i in range(N) if lo[i]!=hi[i]); c=lo[j]+1
    return [j,c,tree(lo,put(hi,j,c-1)),tree(put(lo,j,c),hi)]
t=tree(ZERO,U)
pure={i:register(witness(put(ZERO,i,U[i]+1))) for i in range(2,13) if i!=12 or K==48}
assert None not in wits
print(K,'nodes',nodes,'witnesses',len(wits),'type counts',{s:sum(w[0]==s for w in wits) for s in ('cut','weighted','pair','lift')},'bytes',len(json.dumps(t)),flush=True)
Path(f'desc{K}.json').write_text(json.dumps(dict(k=K,upper=U,pure=pure,witnesses=wits,tree=t)))
