/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 43) > 1573` (`w(2; 3, 43) >= 1574`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_43_1573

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

def red : Nat := 0x40000000200100010000a180000000800000000c0000021001000000041000204000c0000500000028004000000202000000020004001090000000020840000010200000810004000000080200000041000000402980000800040000000800008080400004200090008100004000000002000000002001034000800a0000000010c00a0000000400000000200000208010800005002000000c04000000020000081200080000008040000004400000000048000120000000040400000020004

def blue : Nat := (2 ^ 1573 - 1) ^^^ red

theorem no_red_3ap : clear 1573 3 red = true := by
  decide +kernel

theorem no_blue_43ap : clear 1573 43 blue = true := by
  decide +kernel

theorem vdw_w2_3_43_gt_1573_cert :
    clear 1573 3 red = true ∧ clear 1573 43 blue = true :=
  ⟨no_red_3ap, no_blue_43ap⟩

end VdWCert_43_1573
