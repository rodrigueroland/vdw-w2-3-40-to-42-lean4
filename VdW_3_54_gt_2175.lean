/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 54) > 2175` (`w(2; 3, 54) >= 2176`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_54_2175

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

def red : Nat := 0x820100000000000008040010200000000200000000500080120000008000040000004000004002000a04000001000c000004000040020000000000080000003000000000400300000000004880000400000000029000000000002000000808800400000000440b000000000100000100021410000080000000040000000000010800000104400000002004204000000000200000008000102000000000400006801000000000081000030000000000082000a200000200400110000000010000009000000000204800000400000000000100040002081008000000000120000200200000000800200011400000080000808000040010100200000004c00000000000080040000000000

def blue : Nat := (2 ^ 2175 - 1) ^^^ red

theorem no_red_3ap : clear 2175 3 red = true := by
  decide +kernel

theorem no_blue_54ap : clear 2175 54 blue = true := by
  decide +kernel

theorem vdw_w2_3_54_gt_2175_cert :
    clear 2175 3 red = true ∧ clear 2175 54 blue = true :=
  ⟨no_red_3ap, no_blue_54ap⟩

end VdWCert_54_2175
