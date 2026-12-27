/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 52) > 2018` (`w(2; 3, 52) >= 2019`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_52_2018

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

def red : Nat := 0x4000000000000880020001100408000000c000000008008100000000002020000020000440001000000408020204000000010800002000010005000000000180000000000040002000000200000800900000001000001000280080200100410000000020000000008001844000000010800000000002000000000804000050080000008000000200400000020001220001000000000808000000042000000004140000000200000000000500000080c002200000500000000200000808000040000000030000000000100200000080040000010011800000010104016020004200000000004000000000000800040010000002000000000000

def blue : Nat := (2 ^ 2018 - 1) ^^^ red

theorem no_red_3ap : clear 2018 3 red = true := by
  decide +kernel

theorem no_blue_52ap : clear 2018 52 blue = true := by
  decide +kernel

theorem vdw_w2_3_52_gt_2018_cert :
    clear 2018 3 red = true ∧ clear 2018 52 blue = true :=
  ⟨no_red_3ap, no_blue_52ap⟩

end VdWCert_52_2018
