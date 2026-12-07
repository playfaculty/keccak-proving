import FrontierModel

namespace FrontierCensus
open CountProfiles

instance (k w h : ℕ) : Decidable (Pass k w h) := by unfold Pass; infer_instance
instance (k : ℕ) (p : Row) (r : ℕ) : Decidable (Dim k p r) := by unfold Dim; infer_instance
instance (k W : ℕ) (q : Row) : Decidable (Compatible k W q) := by unfold Compatible; infer_instance

/-- A compact representation of a fixed 13-coordinate test profile (four bits per count). -/
def digits (n : ℕ) : Row := fun i => (n >>> (4*i.val)) % 16

/-- Possible reasons a selected subprofile contradicts one of the necessary inequalities. -/
inductive Obstruction where
  | cut
  | weighted (r : ℕ)
  | pair (q r : ℕ)
  | lift (q r M : ℕ)
  deriving Inhabited

/-- Validity is checked independently of the generator. -/
def Obstruction.Valid (k : ℕ) (p : Row) : Obstruction → Prop
  | .cut => ¬Pass k (total p weight) (total p cost)
  | .weighted r => Dim k p r ∧ (2^r-1)*(total p weight-(width k+1)) <
      total p (fun i => weight i * zeros r i)
  | .pair n r => let q := digits n
    Fits q p ∧ Dim k p r ∧ 2^r ≤ total q (zeros r) ∧ Compatible k (total p weight) q
  | .lift n r M => let q := digits n
    Fits q p ∧ Dim k p r ∧ 2^(r-1)+M < total q (zeros r) ∧
      ∀ i, 0<q i → total p weight ≤ width k+1+weight i ∧ zeros r i ≤ M

instance (k : ℕ) (p : Row) (o : Obstruction) : Decidable (o.Valid k p) := by
  cases o <;> unfold Obstruction.Valid <;> infer_instance

/-- A valid obstruction in any subprofile excludes the entire box above it. -/
theorem prevents {k : ℕ} {x p : Row} (a : Admissible k x) (fits : Fits p x)
    (o : Obstruction) (v : o.Valid k p) : False := by
  cases o with
  | cut => exact v (a.cut p fits)
  | weighted r => exact (Nat.not_lt_of_le (a.weighted p r fits v.1)) v.2
  | pair n r =>
    exact (Nat.not_le_of_lt (a.pair p _ r fits v.1 v.2.1 v.2.2.2)) v.2.2.1
  | lift n r M =>
    exact (Nat.not_lt_of_le (a.lift p _ r M fits v.1 v.2.1 v.2.2.2)) v.2.2.1

/-- A coordinate-wise update to a box corner. -/
def put (p : Row) (j : Fin 13) (v : ℕ) : Row := fun i => if i=j then v else p i

/-- The two numerical endpoint rows, ordered by their cubic multiplicity. -/
def endpoint (b : Bool) : Row :=
  if b then ![0,5,9,0,0,0,0,0,0,0,0,0,0] else ![1,4,8,1,0,0,0,0,0,0,0,0,0]

/-- The arithmetic coverage conclusion at both endpoints. -/
def Result (k : ℕ) (p : Row) : Prop := k=48 ∧ (p=endpoint false ∨ p=endpoint true)

/-- Boxes excluded simultaneously by the place budgets and by the marked reader bounds. -/
def Skip (k : ℕ) (lo hi : Row) : Prop :=
  11<lo 0+lo 1 ∨ 11+total hi loss+(if lo 1<10 then hi 12 else 0)<k ∨ 6+total hi smallCost<k

instance (k : ℕ) (lo hi : Row) : Decidable (Skip k lo hi) := by unfold Skip; infer_instance

private theorem total_mono {p q : Row} (h : Fits p q) (f : Row) : total p f ≤ total q f :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)

private theorem skip_sound {k : ℕ} {x lo hi : Row} (a : Admissible k x)
    (low : Fits lo x) (high : Fits x hi) (s : Skip k lo hi) : False := by
  rcases s with h | h | h
  · have := a.slots
    have := low 0
    have := low 1
    omega
  · have marked := a.marked
    have base := total_mono high loss
    have q := low 1
    have top := high 12
    split at h <;> split at marked <;> omega
  · have := a.small
    have := total_mono high smallCost
    omega

/-- An interval cover, evaluated over the exact fixed-size profile catalogue. -/
inductive Box (n : ℕ) where
  | skip
  | bad (i : Fin n)
  | row (b : Bool)
  | branch (j : Fin 13) (v : ℕ) (left right : Box n)

/-- Each accepted leaf either violates a necessary bound or equals an explicit retained row. -/
def Box.check {n : ℕ} (k : ℕ) (code : Fin n → ℕ) : Box n → Row → Row → Bool
  | .skip,lo,hi => decide (Skip k lo hi)
  | .bad i,lo,_ => decide (Fits (digits (code i)) lo)
  | .row b,lo,hi => decide (k=48 ∧ Fits (endpoint b) lo ∧ Fits hi (endpoint b))
  | .branch j v left right,lo,hi =>
    left.check k code lo (put hi j (v-1)) && right.check k code (put lo j v) hi

/-- A checked interval cover is exhaustive, including both sides of each integer split. -/
theorem Box.sound {n k : ℕ} {x : Row} (a : Admissible k x) (code : Fin n → ℕ)
    (safe : ∀ i, ¬Fits (digits (code i)) x) (t : Box n) (lo hi : Row)
    (ok : t.check k code lo hi=true) (low : Fits lo x) (high : Fits x hi) : Result k x := by
  induction t generalizing lo hi with
  | skip => exact (skip_sound a low high (of_decide_eq_true ok)).elim
  | bad w =>
    have h : Fits (digits (code w)) lo := of_decide_eq_true ok
    exact (safe w (fun i => (h i).trans (low i))).elim
  | row b =>
    obtain ⟨hk,p,q⟩ : k=48 ∧ Fits (endpoint b) lo ∧ Fits hi (endpoint b) := of_decide_eq_true ok
    have eq : x=endpoint b := funext fun i => Nat.le_antisymm ((high i).trans (q i)) ((p i).trans (low i))
    cases b <;> simp_all [Result]
  | branch j v l r ih jh =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases test : x j<v
    · apply ih lo (put hi j (v-1)) hl low
      intro i
      by_cases eq : i=j
      · subst i; simp only [put,ite_true]; omega
      · simpa [put,eq] using high i
    · apply jh (put lo j v) hi hr _ high
      intro i
      by_cases eq : i=j
      · subst i; simp only [put,ite_true]; omega
      · simpa [put,eq] using low i

end FrontierCensus

namespace FrontierCensus
open CountProfiles

/-- A checked obstruction against every arithmetic profile containing its digits. -/
structure Barrier (k : ℕ) where
  code : ℕ
  exclude {x : Row} : Admissible k x → ¬Fits (digits code) x

/-- Package a finite obstruction after checking its exact numerical inequalities. -/
def checked (k n : ℕ) (o : Obstruction) (v : o.Valid k (digits n)) : Barrier k :=
  ⟨n,fun a fits => prevents a fits o v⟩

end FrontierCensus
