/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 69) > 3315` (`w(2; 3, 69) >= 3316`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_69_3315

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

def red : Nat := 0x100800000000000010004000000001000000080001200000000000000082800005022000000000000844000000000108000000000000002310000000080004000000000000000210000000c2000000000004004080200000001000000000000080000000080180014200000000000000810420000000008000000000800000005001018000000000000008001000010000003000000000020000041000000000008000000008000000440004000100002090000000100000008000400010400000000000040200000000000810000000000000240880000044000000000000200000000000000100000002000000402804001000800010000000000000020000002000001000000000021000008100000004000100000000001400010002024000000000004100080000001400020000020120041200000000001000000000084000000001000000020000000000440008800080102000048000000000100000000000008002000000100000004000000008010000008000020000000000000000840002000000000000020000000100000000000000000

def blue : Nat := (2 ^ 3315 - 1) ^^^ red

theorem no_red_3ap : clear 3315 3 red = true := by
  decide +kernel

theorem no_blue_69ap : clear 3315 69 blue = true := by
  decide +kernel

theorem vdw_w2_3_69_gt_3315_cert :
    clear 3315 3 red = true ∧ clear 3315 69 blue = true :=
  ⟨no_red_3ap, no_blue_69ap⟩

end VdWCert_69_3315
