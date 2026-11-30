import CollapseFromObservation.DomainReadings
import CollapseFromObservation.DomainWaves
import CollapseFromObservation.DomainCollapse
import CollapseFromObservation.DomainObservation

/-! DOMAIN-1. All declared theorems and all kernel-generated theorem helpers in its certified modules. -/

-- This generated inventory deliberately prints the helpers of this exact build.
set_option linter.auxLemma false

#print axioms CollapseFromObservation.Domain.DJoint.eq_1
#print axioms CollapseFromObservation.Domain.DSpace.eq_1
#print axioms CollapseFromObservation.Domain.FlavourTime._proof_1
#print axioms CollapseFromObservation.Domain.ModeByMode.eq_1
#print axioms CollapseFromObservation.Domain.both_repeats_iff
#print axioms CollapseFromObservation.Domain.ceShares._proof_1
#print axioms CollapseFromObservation.Domain.ceShares._proof_2
#print axioms CollapseFromObservation.Domain.ceShares.eq_1
#print axioms CollapseFromObservation.Domain.ce_direct_readout
#print axioms CollapseFromObservation.Domain.ce_joint_split
#print axioms CollapseFromObservation.Domain.ce_mem
#print axioms CollapseFromObservation.Domain.ce_no_full_bin
#print axioms CollapseFromObservation.Domain.colour_line_sign
#print axioms CollapseFromObservation.Domain.dJoint_all_shares
#print axioms CollapseFromObservation.Domain.dJoint_iff_lattice
#print axioms CollapseFromObservation.Domain.dJoint_iff_trip_wave
#print axioms CollapseFromObservation.Domain.dJoint_photon_iff
#print axioms CollapseFromObservation.Domain.dJoint_transfer_one_click
#print axioms CollapseFromObservation.Domain.dSpace_collapse_chain
#print axioms CollapseFromObservation.Domain.dSpace_iff_lattices
#print axioms CollapseFromObservation.Domain.dSpace_iff_trip_waves
#print axioms CollapseFromObservation.Domain.dSpace_imp_dJoint
#print axioms CollapseFromObservation.Domain.dSpace_one_click
#print axioms CollapseFromObservation.Domain.dSpace_one_unit
#print axioms CollapseFromObservation.Domain.dSpace_single_iff
#print axioms CollapseFromObservation.Domain.electricColour._proof_1
#print axioms CollapseFromObservation.Domain.electricColour.eq_1
#print axioms CollapseFromObservation.Domain.electric_colour_joint_only
#print axioms CollapseFromObservation.Domain.electric_colour_joint_only._simp_1_2
#print axioms CollapseFromObservation.Domain.flavour_domain_difference
#print axioms CollapseFromObservation.Domain.flavour_repeats
#print axioms CollapseFromObservation.Domain.flavour_time_iff
#print axioms CollapseFromObservation.Domain.flavour_wave_lattice
#print axioms CollapseFromObservation.Domain.modes_imply_weighted_turn
#print axioms CollapseFromObservation.Domain.one_click_iff_placement
#print axioms CollapseFromObservation.Domain.orthTrips_of_tagged_pass
#print axioms CollapseFromObservation.Domain.phase_joint_only_iff
#print axioms CollapseFromObservation.Domain.phase_joint_only_iff._simp_1_1
#print axioms CollapseFromObservation.Domain.product_joint_only_iff
#print axioms CollapseFromObservation.Domain.product_joint_only_iff._simp_1_3
#print axioms CollapseFromObservation.Domain.product_turnFactors
#print axioms CollapseFromObservation.Domain.proton_electric_dSpace
#print axioms CollapseFromObservation.Domain.proton_modal_thirds_fail
#print axioms CollapseFromObservation.Domain.proton_modal_thirds_fail._proof_1_1
#print axioms CollapseFromObservation.Domain.proton_modal_thirds_fail._proof_1_2
#print axioms CollapseFromObservation.Domain.singleReturn.eq_1
#print axioms CollapseFromObservation.Domain.spot.eq_1
#print axioms CollapseFromObservation.Domain.spot_mem
#print axioms CollapseFromObservation.Domain.supported_transfer_example
#print axioms CollapseFromObservation.Domain.tagged_pass_iff_orthTrips
#print axioms CollapseFromObservation.Domain.tagged_pass_of_dSpace
#print axioms CollapseFromObservation.Domain.tagged_placement_count
#print axioms CollapseFromObservation.Domain.tagged_placements_iff
#print axioms CollapseFromObservation.Domain.terminal_units_iff_one_click
#print axioms CollapseFromObservation.Domain.turnFactor_add
#print axioms CollapseFromObservation.Domain.two_negative_returns
#print axioms CollapseFromObservation.Domain.up_first_step
#print axioms CollapseFromObservation.Domain.up_flavour_time
#print axioms CollapseFromObservation.Domain.up_flavour_time._simp_1_1
#print axioms CollapseFromObservation.Domain.up_flavour_time._simp_1_2
#print axioms CollapseFromObservation.Domain.up_flavour_time._simp_1_3
#print axioms CollapseFromObservation.Domain.up_flavour_time._simp_1_4
#print axioms CollapseFromObservation.Domain.up_flavour_time._simp_1_5
#print axioms CollapseFromObservation.Domain.up_flavour_time._simp_1_6
#print axioms CollapseFromObservation.Domain.up_flavour_time._simp_1_7
#print axioms CollapseFromObservation.Domain.up_modal_lattice
#print axioms CollapseFromObservation.Domain.up_modes_at_step
#print axioms CollapseFromObservation.Domain.up_shared_period_modes
#print axioms CollapseFromObservation.Trips.turnFactor.eq_1
#print axioms CollapseFromObservation.action.eq_1
-- Integration round (review findings R1, R2 and R6): four further theorems. Their build adds no
-- generated helper (deps.json lists 94 declarations, 90 before).
#print axioms CollapseFromObservation.Domain.partOwns_dSpace_iff_taggedPass
#print axioms CollapseFromObservation.Domain.partOwns_dSpace_iff_orthTrips
#print axioms CollapseFromObservation.Domain.dSpace_without_ownership_no_click
#print axioms CollapseFromObservation.Domain.identity_transfer_iff_placement
