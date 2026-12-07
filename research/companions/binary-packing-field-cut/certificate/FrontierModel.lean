import PackingWidth42

/-! Integer profile constraints at the two proposed width endpoints. -/
namespace FrontierCensus

open CountProfiles

/-- Coordinates count blocks of odd weights from three through twenty-seven. -/
abbrev Row := Profile 13

/-- Input width in the two endpoint cases. -/
def width (k : ℕ) := 2*k - 14

/-- The deficit contributed by one block in a class. -/
def loss (i : Fin 13) := i.val+1

/-- Nonzero relations vanishing on a block in an r-dimensional relation space. -/
def zeros (r : ℕ) (i : Fin 13) := 2^(r-loss i)-1

/-- Reader bound outside the six exceptional small places. -/
def smallCost (i : Fin 13) := cost i - (if i.val=0 ∨ i.val=2 then 1 else 0)

/-- The necessary shortening inequalities for a subprofile of weight w and fee h. -/
def Pass (k w h : ℕ) : Prop :=
  (w < width k →
    k ≤ width k - w + h ∧
    5*k ≤ 3*(width k-w)+8+5*h ∧
    (0<w → 2*k ≤ width k-w+13+2*h) ∧
    (k ≤ 33+h → 2*k ≤ width k-w+12+2*h)) ∧
  (width k ≤ w → k ≤ h)

/-- A positive relation dimension consistent with the local deficit of the selected blocks. -/
def Dim (k : ℕ) (p : Row) (r : ℕ) : Prop :=
  0<r ∧ width k-k+r ≤ total p loss

/-- Distinct blocks in the selected subprofile can share no nonzero vanishing relation. -/
def Compatible (k W : ℕ) (q : Row) : Prop :=
  ∀ i j, 0<q i → 0<q j → (i=j → 2≤q i) → W ≤ width k + weight i + weight j

/-- Kernel and small-place inequalities available from the reader-block decomposition.
Every cut and relation test is imposed on a subprofile of the actual multiplicities. -/
structure Admissible (k : ℕ) (x : Row) : Prop where
  cubes : x 0 ≤ 5
  quints : x 1 ≤ 10
  slots : x 0+x 1 ≤ 11
  top : k=47 → x 12=0
  marked : k ≤ 11 + total x loss + (if x 1<10 then x 12 else 0)
  small : k ≤ 6 + total x smallCost
  cut (p : Row) : Fits p x → Pass k (total p weight) (total p cost)
  weighted (p : Row) (r : ℕ) : Fits p x → Dim k p r →
      total p (fun i => weight i * zeros r i) ≤ (2^r-1)*(total p weight-(width k+1))
  pair (p q : Row) (r : ℕ) : Fits p x → Fits q p → Dim k p r →
      Compatible k (total p weight) q → total q (zeros r) < 2^r
  lift (p q : Row) (r M : ℕ) : Fits p x → Fits q p → Dim k p r →
      (∀ i, 0<q i → total p weight ≤ width k+1+weight i ∧ zeros r i ≤ M) →
      total q (zeros r) ≤ 2^(r-1)+M

end FrontierCensus
