import Lean
import Audit41
import AuditMass41
import AuditCost
import AuditQuota41
import AuditProfile41
open Lean
set_option maxHeartbeats 8000000 in
run_elab do
  let env ← getEnv
  let localMods : Array String := #["Extremal", "Balance", "Graph", "Allocation", "Cut", "Ready", "ThreeCase", "Shapes", "Scalar", "Translate", "Bridge", "Upper", "Optimum", "Orbits", "Row", "Profiles", "Three", "Standard", "Quotients", "DP", "Ranking", "Scan", "Size", "Cycles", "Families", "Chart", "PartitionRow", "Formula", "Active", "Force", "AutoIso", "Main29", "Masked", "Canonical", "EightCounts", "EightRows", "ExactCut", "Labelled", "Supplement", "Cases", "CasesScan", "SmallGraphs", "Tables", "Controls", "Rotation", "Stabilize", "ExtraTests", "Tests", "Audit", "Widths41", "Recover", "Manuscript", "Ordered41", "Pruning41", "Pairing", "Control41", "Checks41", "Audit41", "Short41", "WidthCost", "Layers41", "Cost41", "Join41", "Link41", "Envelope41", "Uniform41", "ControlsCost", "AuditCost", "Mass41", "Rows41", "AuditMass41", "Quota41", "AuditQuota41", "Profile41", "AuditProfile41"]
  let dest ← IO.FS.Handle.mk "inventory.jsonl" .write
  for mi in env.header.modules, md in env.header.moduleData do
    let m := mi.module.toString
    if localMods.contains m then
      dest.putStrLn (Json.mkObj [("module", toJson m), ("count", toJson md.constants.size)]).compress
      for ci in md.constants do
        let ax ← collectAxioms ci.name
        let recd := Json.mkObj [("module", toJson m), ("name", toJson ci.name.toString),
          ("type", toJson (toString ci.type)), ("axioms", toJson (ax.map fun a => a.toString))]
        dest.putStrLn recd.compress
  dest.flush
