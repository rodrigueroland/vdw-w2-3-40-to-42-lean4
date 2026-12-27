/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 47) > 1728` (`w(2; 3, 47) >= 1729`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_47_1728

def starts (m d : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => starts m d j &&& (m >>> ((j + 1) * d))

theorem start_bit {m d a j : Nat} (h : ∀ i ≤ j, m.testBit (a + i * d)) :
    (starts m d j).testBit a = true := by
  induction j with
  | zero =>
    have h0 := h 0 (Nat.le_refl 0)
    simpa [starts] using h0
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    refine ⟨ih (fun i hi => h i (Nat.le_succ_of_le hi)), ?_⟩
    have hs := h (j + 1) (Nat.le_refl (j + 1))
    simpa [Nat.add_comm] using hs

def clear (N k m : Nat) : Bool :=
  (List.range ((N - 1) / (k - 1))).all fun d => starts m (d + 1) (k - 1) == 0

def red : Nat := 0x1004000020400000012008000000001020000002000000100000000040088002020001000020000000210000400004002000000c402000400200800882000000009004000206005000001000900001000000000500020000000510000040200008000004000000080000000400000000009000800200400000102000002000200001420180000010000040100800000084100000200000000090120000042022000c08000000000200400002110000100000000008200100000060800081200000000004008000000400000000010000080000

def blue : Nat := (2 ^ 1728 - 1) ^^^ red

theorem no_red_3ap : clear 1728 3 red = true := by
  decide +kernel

theorem no_blue_47ap : clear 1728 47 blue = true := by
  decide +kernel

theorem vdw_w2_3_47_gt_1728_cert :
    clear 1728 3 red = true ∧ clear 1728 47 blue = true :=
  ⟨no_red_3ap, no_blue_47ap⟩

end VdWCert_47_1728
