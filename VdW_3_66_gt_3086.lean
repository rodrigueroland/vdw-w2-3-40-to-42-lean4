/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 66) > 3086` (`w(2; 3, 66) >= 3087`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_66_3086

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

def red : Nat := 0x2040000000000020000400020000000000040010008c00000000000000020000080000410000004000000000290080200100000000001000000000020200000400000002000000000800c0000000000201800402000000000100200010800410000000000010020004000140000008200400010000000008000042000000000040000020000002000080000000004000084040010020100000020000000400000000000000240000000000011000000881a0000000000000608000000000020000000000000210400000000800000040000000482000040001000110000000800000000802000000004100000200002000006400000000004000800000000000000c0000500000000800000000000002000001040800000000000802140004008000000008100020000000400000002008000100000000000208000010020000000000080000000082060000000000000044000100840000000000108000000400000010000002002041000000000004008020000000000000000

def blue : Nat := (2 ^ 3086 - 1) ^^^ red

theorem no_red_3ap : clear 3086 3 red = true := by
  decide +kernel

theorem no_blue_66ap : clear 3086 66 blue = true := by
  decide +kernel

theorem vdw_w2_3_66_gt_3086_cert :
    clear 3086 3 red = true ∧ clear 3086 66 blue = true :=
  ⟨no_red_3ap, no_blue_66ap⟩

end VdWCert_66_3086
