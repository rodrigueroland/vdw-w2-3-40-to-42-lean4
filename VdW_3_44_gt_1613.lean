/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 44) > 1613` (`w(2; 3, 44) >= 1614`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_44_1613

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

def red : Nat := 0x300000000020010000000200008000004000080000000060060000014808800000000800100000000202801000140020100001011000000000020008480000014100200000081000000080020000000401000000228000002010c000040002000000040000404000000200000800009100200004080300000000100080a0204001000800000060010000000200000000100000004008400002801040200400100000000088040d000000200050200000002000000001220000080000000002400000000220

def blue : Nat := (2 ^ 1613 - 1) ^^^ red

theorem no_red_3ap : clear 1613 3 red = true := by
  decide +kernel

theorem no_blue_44ap : clear 1613 44 blue = true := by
  decide +kernel

theorem vdw_w2_3_44_gt_1613_cert :
    clear 1613 3 red = true ∧ clear 1613 44 blue = true :=
  ⟨no_red_3ap, no_blue_44ap⟩

end VdWCert_44_1613
