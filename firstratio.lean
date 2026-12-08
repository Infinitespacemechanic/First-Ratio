import Mathlib

structure MyMass where
  count : Nat
  h_pos : 0 < count
  area : Nat
  h_area_pos : 0 < area

structure Ratio where
  left : MyMass
  middle : MyMass
  right : MyMass

theorem first_ratio (m : MyMass) :
    ∃ r : Ratio,
      r.left.count > 0 ∧ r.middle.count > 0 ∧ r.right.count > 0 ∧
      r.left.count + r.middle.count + r.right.count = m.count + m.count + m.count ∧
      r.middle.count = m.count := by
  exact ⟨⟨m, m, m⟩, m.h_pos, m.h_pos, m.h_pos, rfl, rfl⟩

def fold (r : Ratio) : MyMass where
  count := r.left.count + r.middle.count + r.right.count
  h_pos := by have h1 := r.left.h_pos; have h2 := r.middle.h_pos; have h3 := r.right.h_pos; omega
  area := r.left.area + r.middle.area + r.right.area
  h_area_pos := by have h1 := r.left.h_area_pos; have h2 := r.middle.h_area_pos; have h3 := r.right.h_area_pos; omega

def unfold (m : MyMass) : Ratio where
  left := m
  middle := m
  right := m

theorem folding_unfolding (r : Ratio) :
    (fold r).count = r.left.count + r.middle.count + r.right.count ∧
    (unfold (fold r)).middle.count > 0 := by
  exact ⟨rfl, (fold r).h_pos⟩

theorem fold_unfold (m : MyMass) :
    (fold (unfold m)).count = m.count + m.count + m.count := rfl

def fulcrumRatio : Ratio where
  left := ⟨96, by omega, 96, by omega⟩
  middle := ⟨60, by omega, 60, by omega⟩
  right := ⟨96, by omega, 96, by omega⟩

theorem fulcrum_96_60_96 :
    fulcrumRatio.left.count = 96 ∧ fulcrumRatio.middle.count = 60 ∧
    fulcrumRatio.right.count = 96 ∧
    fulcrumRatio.left.count + fulcrumRatio.middle.count + fulcrumRatio.right.count = 252 := by
  simp [fulcrumRatio]

theorem fulcrum_balances : fulcrumRatio.left.count = fulcrumRatio.right.count := rfl

theorem fulcrum_at_half :
    fulcrumRatio.left.count + fulcrumRatio.middle.count / 2 = 126 ∧
    (fulcrumRatio.left.count + fulcrumRatio.middle.count + fulcrumRatio.right.count) / 2 = 126 := by
  simp [fulcrumRatio]

theorem fulcrum_ratio_8_5_8 :
    fulcrumRatio.left.count / 12 = 8 ∧ fulcrumRatio.middle.count / 12 = 5 ∧
    fulcrumRatio.right.count / 12 = 8 ∧ 8 + 5 + 8 = 21 ∧ 21 * 12 = 252 ∧
    60 / 12 = 5 ∧ 5 + 5 = 10 := by
  simp [fulcrumRatio]

theorem pi_cut_close : 12 * (Real.pi / 3 - 1) + 12 = 12 * (Real.pi / 3) := by ring
theorem pi_cut_12 : 12 * (Real.pi / 3) = 4 * Real.pi := by ring
theorem ratio_858 : 858 = 6 * 11 * 13 := by norm_num
theorem ratio_252 : 252 = 21 * 12 ∧ 252 = 96 + 60 + 96 := ⟨by norm_num, by norm_num⟩