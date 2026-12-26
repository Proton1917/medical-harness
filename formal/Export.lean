import MedicalHarness.Export

/-! 从 formal/ 运行。默认写标准输出，只有 --write 才更新项目内的交付文件。 -/
def main (args : List String) : IO UInt32 := do
  let path : System.FilePath := "../data/medical-harness.json"
  match args with
  | [] =>
    IO.print (← MedicalHarness.Export.render)
  | ["--v3"] =>
    IO.print (← MedicalHarness.Export.renderV3)
  | ["--write"] =>
    let content ← MedicalHarness.Export.render
    IO.FS.createDirAll "../data"
    IO.FS.writeFile path content
    IO.println s!"已写入 {path}"
  | ["--check"] =>
    let expected ← MedicalHarness.Export.render
    unless ← path.pathExists do
      IO.eprintln s!"找不到 {path}，可用 --write 导出。"
      return 1
    unless (← IO.FS.readFile path) == expected do
      IO.eprintln s!"{path} 与当前原文、模型不符。可用 --write 重新导出。"
      return 1
    IO.println "统一 JSON 与本次底本、五题和全书研究记录一致。"
  | _ =>
    IO.eprintln "用法  lake env lean --run Export.lean [--v3 | --write | --check]"
    return 2
  return 0
