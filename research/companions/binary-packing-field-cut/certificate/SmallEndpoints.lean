import FrontierCheck
namespace FrontierCensus
open CountProfiles

private def four (p : Row) : Row := ![p 0,p 1,p 2,p 3,0,0,0,0,0,0,0,0,0]

private theorem four_eq {b : Bool} {p : Row} (h : Fits p (endpoint b)) : p=four p := by
  funext i
  have hi := h i
  cases b <;> fin_cases i <;> simp [four,endpoint] at * <;> exact hi

private theorem total_four {b : Bool} {p : Row} (h : Fits p (endpoint b)) (f : Row) :
    total p f = p 0 * f 0 + p 1 * f 1 + p 2 * f 2 + p 3 * f 3 := by
  rw [four_eq h]
  simp [four,total,Fin.sum_univ_succ,Nat.add_assoc]

/-- Both terminal occupancy profiles meet every hereditary arithmetic bound. -/
theorem endpoint_admissible (b : Bool) : Admissible 48 (endpoint b) := by
  constructor
  · cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide
  · omega
  · cases b <;> decide
  · cases b <;> decide
  · intro p hp
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    rw [total_four hp,total_four hp]
    cases b <;> norm_num [Pass,width,weight,cost,endpoint] at * <;> omega
  · intro p r hp hr
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have dim := hr.2
    have pos := hr.1
    rw [total_four hp] at dim
    rw [total_four hp,total_four hp]
    have bound : r ≤ 3 := by
      cases b <;> norm_num [width,loss,endpoint] at * <;> omega
    interval_cases r <;> cases b <;> norm_num [width,weight,zeros,loss,endpoint] at * <;> omega
  · intro p q r hp hq hr _
    have fits : Fits q (endpoint b) := fun i => (hq i).trans (hp i)
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have q0 := fits 0
    have q1 := fits 1
    have dim := hr.2
    have pos := hr.1
    rw [total_four hp] at dim
    rw [total_four fits]
    have bound : r ≤ 3 := by
      cases b <;> norm_num [width,loss,endpoint] at * <;> omega
    interval_cases r <;> cases b <;> norm_num [zeros,loss,endpoint] at * <;> omega
  · intro p q r M hp hq hr active
    have fits : Fits q (endpoint b) := fun i => (hq i).trans (hp i)
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have q0 := fits 0
    have q1 := fits 1
    have z0 (h : 0 < q 0) := (active 0 h).2
    have z1 (h : 0 < q 1) := (active 1 h).2
    have dim := hr.2
    have pos := hr.1
    rw [total_four hp] at dim
    rw [total_four fits]
    have bound : r ≤ 3 := by
      cases b <;> norm_num [width,loss,endpoint] at * <;> omega
    interval_cases r <;> cases b <;> norm_num [zeros,loss,endpoint] at * <;> omega

end FrontierCensus
