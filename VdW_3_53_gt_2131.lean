/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 53) > 2131` (`w(2; 3, 53) >= 2132`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_53_2131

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

def red : Nat := 0x40020000000000002400000008000100040000202000020000005100000002000000000008000090000000000201020800048010000000000004000002408000000001200001100000000110004008000008a000820000000000100001020000000001002c00004000000000810000200000008000000000408400800000004410000002100000000000040000000020000105080010000010000000001a044000000004002202000000800000000001280000000004000022400000000018004000000001800000020000000000080140000400000600100000240a00080040000040000084000020000801000001400000000800000000800204000002000000000001000000000

def blue : Nat := (2 ^ 2131 - 1) ^^^ red

theorem no_red_3ap : clear 2131 3 red = true := by
  decide +kernel

theorem no_blue_53ap : clear 2131 53 blue = true := by
  decide +kernel

theorem vdw_w2_3_53_gt_2131_cert :
    clear 2131 3 red = true ∧ clear 2131 53 blue = true :=
  ⟨no_red_3ap, no_blue_53ap⟩

end VdWCert_53_2131
