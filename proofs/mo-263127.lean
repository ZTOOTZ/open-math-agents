import OMAStatements.S_mo_263127
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263127.main := by
  intro t z ht h
  have hfac : (z - t) * (z + t) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h1
  · have hz : z = t := sub_eq_zero.mp h1
    rw [hz]
    exact ht
  · have hz : z = -t := by linear_combination h1
    rw [hz]
    simp [ht]
