import Sbpf.Main

/-! `sbpf-run`: see `Sbpf/Main.lean`. -/

def main : IO UInt32 := Sbpf.Run.main
