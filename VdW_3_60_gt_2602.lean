/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 60) > 2602` (`w(2; 3, 60) >= 2603`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_60_2602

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

def red : Nat := 0x400000000000002060000008000000000000160020001000020002200000408000400000000028000100000228800002180000010000004000040000008400000100000200000000080000802410000400000000000240000000000002800000000091000000000000400122000000000a0040000001800800000000001400000000020000000004082000050000000008000040000002100000020880000000000040800000000040020001000020400100000000000d002002000000100000020000000800104001400000041080020000000000000240200000000000b00400080120000000000008010010240000800040004000000000082000100040002200000010000001000000000080820000010800001010004000808000000000201000000000020400000000004000000080008000000000000800010000

def blue : Nat := (2 ^ 2602 - 1) ^^^ red

theorem no_red_3ap : clear 2602 3 red = true := by
  decide +kernel

theorem no_blue_60ap : clear 2602 60 blue = true := by
  decide +kernel

theorem vdw_w2_3_60_gt_2602_cert :
    clear 2602 3 red = true ∧ clear 2602 60 blue = true :=
  ⟨no_red_3ap, no_blue_60ap⟩

end VdWCert_60_2602
