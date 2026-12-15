/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityTrace
public import Proof.RigidityKernelData
public import Proof.RigidityGramData0
public import Proof.RigidityGramData1
public import Proof.RigidityGramData2

/-! The trace-polynomial expansion, before collecting any coefficients. -/

@[expose] public section

namespace Proof.RigidityCertificate.TraceInput

open RigidityWords RigidityTrace

def word (j : ℕ) : Word := KernelData.words[j]!

def dTerms : Polynomial :=
  [(⟨-2, 4⟩, []), (⟨14, -2⟩, [0]), (⟨5, 3⟩, [1]),
    (⟨14, -2⟩, [2]), (⟨5, 3⟩, [3])]

def localizer1 : Polynomial := [(351, [])] ++
  dTerms.flatMap fun u => dTerms.map fun v => (-(star u.1 * v.1), u.2 ++ v.2)

def localizer2 : Polynomial := [(351, [])] ++
  dTerms.flatMap fun u => dTerms.map fun v => (-(u.1 * star v.1), u.2 ++ v.2)

def row0 (i : Fin 61) : Polynomial :=
  (List.finRange 61).map fun j =>
    (GramData0.gram i j * 169, (word j.val).reverse ++ word i.val)

def row1 (i : Fin 29) : Polynomial :=
  (List.finRange 29).flatMap fun j => localizer1.map fun t =>
    (GramData1.gram i j * t.1, (word j.val).reverse ++ t.2 ++ word i.val)

def row2 (i : Fin 29) : Polynomial :=
  (List.finRange 29).flatMap fun j => localizer2.map fun t =>
    (GramData2.gram i j * t.1, (word j.val).reverse ++ t.2 ++ word i.val)

end Proof.RigidityCertificate.TraceInput
