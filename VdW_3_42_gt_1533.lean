/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 42) > 1533` (`w(2; 3, 42) >= 1534`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_42_1533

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

def red : Nat := 0x800020008000000000402000008000100000000440002060000000018020000210104000000008400000840200000000080081a0100004010000000020011000000201000200000800400010000080844000000002100000000040000000a0000048051000400000000810100800104002200202000200000400000000801000000d080000004000200000020100080000400050900200000200000000300018002000100004000220000008010000021400000200400000000080200000404

def blue : Nat := (2 ^ 1533 - 1) ^^^ red

theorem no_red_3ap : clear 1533 3 red = true := by
  decide +kernel

theorem no_blue_42ap : clear 1533 42 blue = true := by
  decide +kernel

theorem vdw_w2_3_42_gt_1533_cert :
    clear 1533 3 red = true ∧ clear 1533 42 blue = true :=
  ⟨no_red_3ap, no_blue_42ap⟩

end VdWCert_42_1533
