import W47Boxes
import W48Boxes
import SmallEndpoints

namespace FrontierCensus

/-- No nonunit-block multiplicity vector meets the reader and relation constraints at width 80. -/
theorem none47 (p : Row) (h : Admissible 47 p) : False := by
  have eq := (C47.exhaustive h).1
  omega

/-- At width 82, only the two displayed profiles can meet the reader and relation constraints. -/
theorem two48 (p : Row) (h : Admissible 48 p) :
    p = ![1,4,8,1,0,0,0,0,0,0,0,0,0] ∨ p = ![0,5,9,0,0,0,0,0,0,0,0,0,0] :=
  (C48.exhaustive h).2

/-- This is exact for the arithmetic constraints: both surviving rows meet those constraints. -/
theorem admissible48_iff (p : Row) :
    Admissible 48 p ↔ p = endpoint false ∨ p = endpoint true := by
  constructor
  · exact two48 p
  · rintro (rfl | rfl)
    · exact endpoint_admissible false
    · exact endpoint_admissible true

#print axioms admissible48_iff
#print axioms none47
#print axioms two48

end FrontierCensus
