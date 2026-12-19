import DLR

/-!
# Axiom audit for the DLR formalization

Run from the project root (`dlr-lean/`):

    lake env lean scripts/PrintAxioms.lean

Every theorem should depend only on Lean's three standard axioms:
`propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms DLR.not_extensional
#print axioms DLR.WF_step
#print axioms DLR.matching_preserved
#print axioms DLR.ihe_preserved
#print axioms DLR.acyclic_preserved
#print axioms DLR.reachable_conditions
#print axioms DLR.constructible_iff
#print axioms DLR.constructible_iso
#print axioms DLR.embeddable_iff_stage
#print axioms DLR.r3_exists
#print axioms DLR.r3_host
#print axioms DLR.lower_bound
#print axioms DLR.energy_host
#print axioms DLR.min_raw_length
#print axioms DLR.min_raw_length_constructible
#print axioms DLR.r2_commute
#print axioms DLR.exists_proper_extension
#print axioms DLR.not_final_links
#print axioms DLR.energy_lineNet
#print axioms DLR.energy_axisNet
#print axioms DLR.energy_axisPosNet
#print axioms DLR.energy_gridNet
#print axioms DLR.energy_tickNet
#print axioms DLR.nat_order_type
#print axioms DLR.int_order_type
#print axioms DLR.rat_order_type
#print axioms DLR.real_order_type
#print axioms DLR.int_pair_equiv
#print axioms DLR.int_pair_class
#print axioms DLR.rat_pair_equiv
#print axioms DLR.rat_pair_order
#print axioms DLR.sqrt2_no_coprime_pair
#print axioms DLR.sqrt2_irrational_and_rat_not_complete
#print axioms DLR.dedekind_rational_cut
#print axioms DLR.dedekind_complete
#print axioms DLR.complex_not_ordered_field
#print axioms DLR.extends_order
#print axioms DLR.extends_persist
