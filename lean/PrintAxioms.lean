-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import IsingAiryLowerBound
import RegistrySolution

/-!
# Axiom Verification for Paper 261-P (v1.00)

Checks that every one of the 18 library declarations, the consistency witness, and all three
standalone compared theorems in `RegistrySolution` use ONLY Lean's three standard axioms:
`propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms IsingAiryLowerBound.exists_publishedScalingInputs
#print axioms IsingAiryLowerBound.Paper.theorem_1_1
#print axioms IsingAiryLowerBound.Paper.theorem_2_1
#print axioms IsingAiryLowerBound.Paper.lemma_2_2
#print axioms IsingAiryLowerBound.Paper.lemma_2_3
#print axioms IsingAiryLowerBound.Paper.lemma_2_4
#print axioms IsingAiryLowerBound.Paper.lemma_2_5
#print axioms IsingAiryLowerBound.Paper.lemma_2_6
#print axioms IsingAiryLowerBound.Paper.lemma_2_7
#print axioms IsingAiryLowerBound.Paper.lemma_2_8
#print axioms IsingAiryLowerBound.Paper.proposition_3_1
#print axioms IsingAiryLowerBound.Paper.lemma_4_1
#print axioms IsingAiryLowerBound.Paper.proposition_4_2
#print axioms IsingAiryLowerBound.Paper.lemma_5_1
#print axioms IsingAiryLowerBound.Paper.remark_5_2
#print axioms IsingAiryLowerBound.Paper.theorem_5_3
#print axioms IsingAiryLowerBound.Paper.remark_5_4
#print axioms IsingAiryLowerBound.Paper.lemma_6_1
#print axioms IsingAiryLowerBound.Paper.proposition_6_2
#print axioms IsingAiryLowerBound.Registry.airy_first_zero_and_mccoy_wu_rescaling
#print axioms IsingAiryLowerBound.Registry.free_fermion_reflection_and_robin_spectrum
#print axioms IsingAiryLowerBound.Registry.klarner_animals_and_box_gauge
