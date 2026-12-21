/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 45) > 1649` (`w(2; 3, 45) >= 1650`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_45_1649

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

def red : Nat := 0x10000004000000021020000002100000000001008000010000004040002c000000200000020102010000005a000084000000004200000200100000002801800000000020000001400002000200000004000001800000800400000000040080a000080000001000000000ca010000005000000020080040000000400000020404000100b0a0002000800010000000000800604000000c0a0000001000010000024004000200004000000001000180000000001400800000240410000210000800000000010000020000000020

def blue : Nat := (2 ^ 1649 - 1) ^^^ red

theorem no_red_3ap : clear 1649 3 red = true := by
  decide +kernel

theorem no_blue_45ap : clear 1649 45 blue = true := by
  decide +kernel

theorem vdw_w2_3_45_gt_1649_cert :
    clear 1649 3 red = true ∧ clear 1649 45 blue = true :=
  ⟨no_red_3ap, no_blue_45ap⟩

end VdWCert_45_1649
