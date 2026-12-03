import Green88
import Lean.Replay

open Lean Elab Command

/- Rebuild the project's kernel environment from its checked-proof terms,
using the previously built versions of Lean and Mathlib as the base. -/
run_cmd do
  let env ← getEnv
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut external : Array Import := #[]
  let mut projectModules := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`Green88).isPrefixOf mod then
      projectModules := projectModules + 1
      let data := env.header.moduleData[i]!
      for ci in data.constants do
        project := project.insert ci.name ci
    else
      external := external.push { module := mod }

  let targets := #[
    `Green88.line_fourth_moment,
    `Green88.sampling_weighted_bound,
    `Green88.sum_of_two_moments,
    `Green88.rectangular_moments,
    `Green88.rectangular_exponent,
    `Green88.green_88,
    `Green88.DirectedPath.retain_unscaled_intervals,
    `Green88.ColoredTournament.constant_rectangular_cap_four,
    `Green88.ColoredTournament.rectangular_constant_comparison_four,
    `Green88.ColoredTournament.finite_size_constant_comparison_four,
    `Green88.ColoredTournament.rectangular_path_endpoint_four,
    `Green88.ColoredTournament.path_lower_bound_four,
    `Green88.ColoredTournament.finite_size_comparison,
    `Green88.ColoredTournament.reciprocal_exponents,
    `Green88.ColoredTournament.optimal_power_exponent,
    `Green88.ColoredTournament.path_lower_bound_with_log,
    `Green88.ColoredTournament.rectangular_path_cap,
    `Green88.ColoredTournament.rectangular_path_endpoint,
    `Green88.ColoredTournament.path_lower_bound_at_optimal_exponent,
    `Green88.ColoredTournament.pack_uniform_paths,
    `Green88.ColoredTournament.constant_rectangular_cap,
    `Green88.ColoredTournament.rectangular_constant_comparison,
    `Green88.ColoredTournament.finite_size_constant_comparison,
    `Green88.ColoredTournament.rectangular_path_endpoint_11400,
    `Green88.ColoredTournament.path_lower_bound_11400,
    `Green88.ColoredTournament.pack_disjoint_paths,
    `Green88.ColoredTournament.constant_rectangular_cap_364,
    `Green88.ColoredTournament.rectangular_constant_comparison_364,
    `Green88.ColoredTournament.finite_size_constant_comparison_364,
    `Green88.ColoredTournament.rectangular_path_endpoint_364,
    `Green88.ColoredTournament.path_lower_bound_364
  ]
  let base ← importModules external {} 0 (loadExts := false)
  for name in targets do
    unless project.contains name && !base.contains name do
      throwError "incomplete separation for {name}"
  let count := project.toList.countP fun (_, c) => !c.isUnsafe && !c.isPartial
  liftIO <| IO.println s!"Replaying {count} safe, nonpartial declarations in {projectModules} Green88 modules."

  let checked ← base.toKernelEnv.replay project
  for name in targets do
    unless (checked.find? name).isSome do
      throwError "target missing after replay {name}"
  liftIO <| IO.println s!"PASS: recovered all {targets.size} target declarations in the replayed environment."
