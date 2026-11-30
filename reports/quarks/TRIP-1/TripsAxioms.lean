import CollapseFromObservation

/-!
# TRIP-1 axiom scan

`#print axioms` for every theorem of the five certified Trips modules of the library
`CollapseFromObservation`. Run from the package root with
`lake env lean reports/quarks/TRIP-1/TripsAxioms.lean`. Expected: every line names only
`propext`, `Classical.choice` and `Quot.sound` (or no axioms).
-/

open CollapseFromObservation.Trips

-- TripsMath (Part A)
#print axioms geomSum_one
#print axioms geomAvg_one
#print axioms norm_geomSum_le
#print axioms tendsto_geomAvg_zero
#print axioms tendsto_geomAvg_one
#print axioms tendsto_geomAvg
#print axioms geomAvg_limit_ne_zero_iff
#print axioms geomSum_bounded_iff
#print axioms hasSum_abel
#print axioms tendsto_abelValue
#print axioms tendsto_abelUnnormalized
#print axioms norm_geomSum_le_of_norm_le
#print axioms tendsto_geomAvg_zero_of_norm_lt_one
#print axioms turnFactor_pow
#print axioms tripSum_eq
#print axioms tripAvg_eq
#print axioms norm_turnFactor
#print axioms turnFactor_div_eq_one_iff
#print axioms turnFactor_eq_one_iff
#print axioms norm_turnFactor_sub_one
#print axioms sin_pi_mul_ne_zero_of_not_int
#print axioms tripAvg_of_int
#print axioms norm_tripSum_le
#print axioms tendsto_tripAvg_zero
#print axioms tendsto_tripAvg
#print axioms tripAvg_limit_ne_zero_iff

-- TripsWholeTurn (Part B)
#print axioms TripRoutes.amp_eq_pow
#print axioms TripRoutes.partialSum_eq
#print axioms TripRoutes.average_eq
#print axioms TripRoutes.waveExists_iff
#print axioms TripRoutes.partialSum_bounded_iff
#print axioms TripRoutes.abel_of_eachTrip
#print axioms TripRoutes.no_wave_of_lossy
#print axioms tripPhase_iff_return_one
#print axioms tripFactor_eq
#print axioms wave_exists_iff_wholeTurn
#print axioms wave_exists_iff_int
#print axioms unbounded_iff_wholeTurn
#print axioms wave_exists_iff_return
#print axioms eps_eq_dot_Dq
#print axioms rot_two_pi
#print axioms rot_zero
#print axioms hasDerivAt_rot
#print axioms dot_rot_Dq_rot
#print axioms turnOneForm_eq
#print axioms electric_turn_action
#print axioms electric_turn_returns
#print axioms electric_whole_turn
#print axioms returnRoutes_eachTrip
#print axioms without_tripPhase_every_circulation
#print axioms circulation_half
#print axioms tripPhase_not_implied

-- TripsCycles (Part B, the circle spaces)
#print axioms hasDerivAt_orbit
#print axioms normSq_orbit
#print axioms star_mul_real_I_mul
#print axioms orbitOneForm_eq
#print axioms cycle_action
#print axioms orbit_eq_smul
#print axioms cycle_wave_exists_iff
#print axioms closing_of_two_pi
#print axioms reading_electricTurn
#print axioms normSq_sqrt_ofReal
#print axioms electric_cycles_differ
#print axioms exp_neg_int_two_pi
#print axioms circle_common_returns
#print axioms circle_time_returns
#print axioms circle_translation_returns
#print axioms circle_closings
#print axioms inertia_cycles_differ

-- TripsColour (Part C)
#print axioms reading_translation
#print axioms reading_common
#print axioms reading_time
#print axioms exp_neg_band_two_pi
#print axioms exp_neg_band_four_pi
#print axioms exp_neg_abs_band_four_pi
#print axioms colour_circuit_returns_neg
#print axioms colour_double_circuit_returns
#print axioms colour_common_returns
#print axioms colour_time_returns
#print axioms colour_cycle_actions
#print axioms neg_exp_eq_one_iff
#print axioms colour_closings
#print axioms same_lattice_up_to_unit
#print axioms circuit_closing_imp_double
#print axioms circuit_closing_excludes_zero
#print axioms lowest_band_readings
#print axioms neutral_pair_closings
#print axioms band_zero
#print axioms band_neg_one
#print axioms band_one
#print axioms not_halfInt_one
#print axioms not_int_half
#print axioms not_int_third
#print axioms lowest_line_closings
#print axioms quarter_pair_closings
#print axioms overtone_closings

-- TripsFibreData (Part D)
#print axioms occ_tripAveragedParts
#print axioms tendsto_tripAveragedParts
#print axioms survivorFactor_smul_eq_self_iff
#print axioms survivesPartTrips_iff_wholesAreParts
#print axioms exists_nonzero_enum
#print axioms fibreData_of_wholesAreParts
#print axioms partTrips_gives_both
#print axioms fibreDataOrth_imp_fibreData
#print axioms contract_rank_one
#print axioms contract_sum
#print axioms contract_rank_sum
#print axioms wholesAreParts_of_fibreDataOrth
#print axioms fibreDataOrth_of_wholesAreParts
#print axioms fibreDataOrth_iff_wholesAreParts
#print axioms two_units_counterexample_not_orth
#print axioms survivesOwnTrips_iff
#print axioms orthTrips_iff_fibreDataOrth
#print axioms orthTrips_one_unit_placement
#print axioms orthTrips_placements
#print axioms without_observation_orthTrips
#print axioms observation_orthTrips_iff_placement
#print axioms jointTrips_not_fibreData
#print axioms trip_readings_agree_one_part
#print axioms tripDomain_not_implied
