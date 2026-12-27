/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 57) > 2387` (`w(2; 3, 57) >= 2388`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_57_2387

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

def red : Nat := 0x2000005000000040080000000000401020010000000000200004000000a200000020000004000001009010000002000080040000080000000030000280900000000000400000030000000000000a0000000002440004000000010004880000000028010000000600200000000200580000000008000000001020800014000000002000000400000840000008220000000000010200000000010008000400008100040000000000340080000000004001000800000000004100050000000002000c804000000000080080000000000240100020008000000000002000104080000000010001000000000020000040010000c8000000000201040000000082800800010800000000000010020220040024000000000000081000000080000100000000000000

def blue : Nat := (2 ^ 2387 - 1) ^^^ red

theorem no_red_3ap : clear 2387 3 red = true := by
  decide +kernel

theorem no_blue_57ap : clear 2387 57 blue = true := by
  decide +kernel

theorem vdw_w2_3_57_gt_2387_cert :
    clear 2387 3 red = true ∧ clear 2387 57 blue = true :=
  ⟨no_red_3ap, no_blue_57ap⟩

end VdWCert_57_2387
