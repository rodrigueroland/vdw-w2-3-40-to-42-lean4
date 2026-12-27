/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 56) > 2305` (`w(2; 3, 56) >= 2306`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_56_2305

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

def red : Nat := 0x8000000020010000100002080000000000001000040000022004102000000004042000200800000000001014028080000040010000000000100480000000000200000018000000000000410800000012200001000000080024400000000008080000003001000000001002c00000000040000000008504000020000000010000000000004200000041100000000001081000000000080000002000040800000000100001a004000000000200080040000000000208002880000080100044000000000000402400000000001200800100040000400040010000820080000000000008000100000000000200080006100000000000202000000004100000000c400000020000000018000000000060000080000000008000000000

def blue : Nat := (2 ^ 2305 - 1) ^^^ red

theorem no_red_3ap : clear 2305 3 red = true := by
  decide +kernel

theorem no_blue_56ap : clear 2305 56 blue = true := by
  decide +kernel

theorem vdw_w2_3_56_gt_2305_cert :
    clear 2305 3 red = true ∧ clear 2305 56 blue = true :=
  ⟨no_red_3ap, no_blue_56ap⟩

end VdWCert_56_2305
