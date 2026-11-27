import CompiledRename000000
import CompiledRename016432
import CompiledRename032864
import CompiledRename049296
import CompiledRename065728
import CompiledRename082160
import CompiledRename098592
import CompiledRename115024
import CompiledRename131456
import CompiledRename147888
import CompiledRename164320
import CompiledRename180752
import CompiledRename197184
import CompiledRename213616
import CompiledRename230048
import CompiledRename246480
import CompiledRename262912
import CompiledRename279344
import CompiledRename295776
import CompiledRename312208
import CompiledRename328640
import CompiledRename345072
import CompiledRename361504
import CompiledRename377936
import CompiledRename394368
import CompiledRename410800
import CompiledRename427232
import CompiledRename443664
import CompiledRename460096
import CompiledRename476528
import CompiledRename492960
import CompiledRename509392
import CompiledRename525824
import CompiledRename542256
import CompiledRename558688
import CompiledRename575120
import CompiledRename591552
import CompiledRename607984
import CompiledRename624416
import CompiledRename640848
import CompiledRename657280
import CompiledRename673712
import CompiledRename690144
import CompiledRename706576
import CompiledRename723008
import CompiledRename739440
import CompiledRename755872
import CompiledRename772304
import CompiledRename788736
import CompiledRename805168
namespace TernaryEdit35.Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem closedFast01 : ∀ m∈reg13.entries, renameMask 5 0 1 m∈reg13.entries := by
  apply registry_closed
  have ok : OnRange (fun i => renameTest01 i=true) 0 821520 := (range_join (range_join (range_join (range_join (range_join compRen01x0 (range_join compRen01x16432 compRen01x32864)) (range_join compRen01x49296 (range_join compRen01x65728 compRen01x82160))) (range_join (range_join compRen01x98592 (range_join compRen01x115024 compRen01x131456)) (range_join compRen01x147888 (range_join compRen01x164320 compRen01x180752)))) (range_join (range_join (range_join compRen01x197184 (range_join compRen01x213616 compRen01x230048)) (range_join compRen01x246480 (range_join compRen01x262912 compRen01x279344))) (range_join (range_join compRen01x295776 (range_join compRen01x312208 compRen01x328640)) (range_join (range_join compRen01x345072 compRen01x361504) (range_join compRen01x377936 compRen01x394368))))) (range_join (range_join (range_join (range_join compRen01x410800 (range_join compRen01x427232 compRen01x443664)) (range_join compRen01x460096 (range_join compRen01x476528 compRen01x492960))) (range_join (range_join compRen01x509392 (range_join compRen01x525824 compRen01x542256)) (range_join compRen01x558688 (range_join compRen01x575120 compRen01x591552)))) (range_join (range_join (range_join compRen01x607984 (range_join compRen01x624416 compRen01x640848)) (range_join compRen01x657280 (range_join compRen01x673712 compRen01x690144))) (range_join (range_join compRen01x706576 (range_join compRen01x723008 compRen01x739440)) (range_join (range_join compRen01x755872 compRen01x772304) (range_join compRen01x788736 compRen01x805168))))))
  intro i l h
  rw [←fast_rename_eq 0 1 _ ren01Route]
  exact ok i l h
theorem closedFast12 : ∀ m∈reg13.entries, renameMask 5 1 2 m∈reg13.entries := by
  apply registry_closed
  have ok : OnRange (fun i => renameTest12 i=true) 0 821520 := (range_join (range_join (range_join (range_join (range_join compRen12x0 (range_join compRen12x16432 compRen12x32864)) (range_join compRen12x49296 (range_join compRen12x65728 compRen12x82160))) (range_join (range_join compRen12x98592 (range_join compRen12x115024 compRen12x131456)) (range_join compRen12x147888 (range_join compRen12x164320 compRen12x180752)))) (range_join (range_join (range_join compRen12x197184 (range_join compRen12x213616 compRen12x230048)) (range_join compRen12x246480 (range_join compRen12x262912 compRen12x279344))) (range_join (range_join compRen12x295776 (range_join compRen12x312208 compRen12x328640)) (range_join (range_join compRen12x345072 compRen12x361504) (range_join compRen12x377936 compRen12x394368))))) (range_join (range_join (range_join (range_join compRen12x410800 (range_join compRen12x427232 compRen12x443664)) (range_join compRen12x460096 (range_join compRen12x476528 compRen12x492960))) (range_join (range_join compRen12x509392 (range_join compRen12x525824 compRen12x542256)) (range_join compRen12x558688 (range_join compRen12x575120 compRen12x591552)))) (range_join (range_join (range_join compRen12x607984 (range_join compRen12x624416 compRen12x640848)) (range_join compRen12x657280 (range_join compRen12x673712 compRen12x690144))) (range_join (range_join compRen12x706576 (range_join compRen12x723008 compRen12x739440)) (range_join (range_join compRen12x755872 compRen12x772304) (range_join compRen12x788736 compRen12x805168))))))
  intro i l h
  rw [←fast_rename_eq 1 2 _ ren12Route]
  exact ok i l h
end TernaryEdit35.Fast
