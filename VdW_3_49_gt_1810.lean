/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 49) > 1810` (`w(2; 3, 49) >= 1811`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_49_1810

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

def red : Nat := 0x800002000000100000000000800008000000c020000400000402000100004201000000104000000000408000001000000000a020005800040000002400000200010004100100000008000000004200800400040000040000000300400100090000000000200000061002000020000010000002000000a00000004000a080000000800001000820000a0441400000080000200800100004000880000010000001000000020002840000004400008000000401100108000008280000004000000808000000401000000000010080002004000200800080020000400200020000

def blue : Nat := (2 ^ 1810 - 1) ^^^ red

theorem no_red_3ap : clear 1810 3 red = true := by
  decide +kernel

theorem no_blue_49ap : clear 1810 49 blue = true := by
  decide +kernel

theorem vdw_w2_3_49_gt_1810_cert :
    clear 1810 3 red = true ∧ clear 1810 49 blue = true :=
  ⟨no_red_3ap, no_blue_49ap⟩

end VdWCert_49_1810
