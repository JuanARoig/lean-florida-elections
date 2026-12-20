import Florida

/-!
# Worked examples and the 2018 Florida results
The 2018 records are official final counts. The calculations compare
numbers with thresholds. They do not reconstruct either unofficial return.
-/
namespace Florida

/-- Governor, U.S. Senator, Commissioner of Agriculture. Candidate A and B
are the first two columns shown in each official report. All remaining
candidate columns, including write-ins, are summed in the third field. -/
structure CountyRow where
  name : String
  governor : Votes
  senate : Votes
  agriculture : Votes
  deriving Repr

-- Florida Division of Elections, November 6, 2018. URLs and method in SOURCES.md.
def rows2018 : List CountyRow := [
  ⟨"Alachua", ⟨41278,72711,1205⟩, ⟨40599,74493,20⟩, ⟨41605,70829,0⟩⟩,
  ⟨"Baker", ⟨8687,1760,95⟩, ⟨8579,1945,1⟩, ⟨8685,1711,0⟩⟩,
  ⟨"Bay", ⟨45709,16757,865⟩, ⟨46681,16723,7⟩, ⟨45751,17033,0⟩⟩,
  ⟨"Bradford", ⟨7698,2671,136⟩, ⟨7576,2879,1⟩, ⟨7770,2591,0⟩⟩,
  ⟨"Brevard", ⟨162213,114921,4454⟩, ⟨160305,121112,56⟩, ⟨159030,117231,0⟩⟩,
  ⟨"Broward", ⟨222012,482152,5015⟩, ⟨211397,472239,0⟩, ⟨214161,479457,0⟩⟩,
  ⟨"Calhoun", ⟨3576,923,110⟩, ⟨3586,1033,0⟩, ⟨3527,1014,0⟩⟩,
  ⟨"Charlotte", ⟨54102,31248,1546⟩, ⟨52916,33525,16⟩, ⟨53008,32042,0⟩⟩,
  ⟨"Citrus", ⟨47729,21197,1972⟩, ⟨48008,22660,15⟩, ⟨47307,22553,0⟩⟩,
  ⟨"Clay", ⟨64401,28150,931⟩, ⟨65639,27718,11⟩, ⟨65567,26587,0⟩⟩,
  ⟨"Collier", ⟨100303,53594,1556⟩, ⟨101266,54390,6⟩, ⟨98417,53557,0⟩⟩,
  ⟨"Columbia", ⟨17426,7105,312⟩, ⟨17234,7505,6⟩, ⟨17508,7005,0⟩⟩,
  ⟨"Desoto", ⟨5663,3059,180⟩, ⟨5503,3328,0⟩, ⟨5628,3180,0⟩⟩,
  ⟨"Dixie", ⟨4663,1008,130⟩, ⟨4442,1322,0⟩, ⟨4671,1050,0⟩⟩,
  ⟨"Duval", ⟨179902,196612,3434⟩, ⟨185904,192381,45⟩, ⟨184673,187581,0⟩⟩,
  ⟨"Escambia", ⟨74719,52835,1813⟩, ⟨75947,52891,17⟩, ⟨75306,52005,0⟩⟩,
  ⟨"Flagler", ⟨30951,21183,682⟩, ⟨31467,21419,11⟩, ⟨30638,21325,0⟩⟩,
  ⟨"Franklin", ⟨3508,1790,122⟩, ⟨3404,2011,0⟩, ⟨3447,1887,0⟩⟩,
  ⟨"Gadsden", ⟨6200,13712,146⟩, ⟨6051,13945,1⟩, ⟨6329,13488,0⟩⟩,
  ⟨"Gilchrist", ⟨5975,1282,109⟩, ⟨5703,1633,0⟩, ⟨5985,1332,0⟩⟩,
  ⟨"Glades", ⟨2647,1095,88⟩, ⟨2666,1156,1⟩, ⟨2744,1066,0⟩⟩,
  ⟨"Gulf", ⟨4265,1511,120⟩, ⟨4321,1580,0⟩, ⟨4312,1505,0⟩⟩,
  ⟨"Hamilton", ⟨2908,1591,53⟩, ⟨2856,1671,0⟩, ⟨2898,1618,0⟩⟩,
  ⟨"Hardee", ⟨4486,1802,110⟩, ⟨4455,1916,0⟩, ⟨4485,1805,0⟩⟩,
  ⟨"Hendry", ⟨5177,3516,180⟩, ⟨5304,3542,0⟩, ⟨5389,3413,0⟩⟩,
  ⟨"Hernando", ⟨49671,29426,1517⟩, ⟨49501,30798,14⟩, ⟨48774,30719,0⟩⟩,
  ⟨"Highlands", ⟨26285,12783,689⟩, ⟨26282,13398,6⟩, ⟨26017,13392,0⟩⟩,
  ⟨"Hillsborough", ⟨234835,281598,6430⟩, ⟨239641,281661,72⟩, ⟨228457,283285,0⟩⟩,
  ⟨"Holmes", ⟨5940,737,96⟩, ⟨5919,856,0⟩, ⟨5958,791,0⟩⟩,
  ⟨"Indian River", ⟨44925,28460,867⟩, ⟨44798,29195,11⟩, ⟨44655,27940,0⟩⟩,
  ⟨"Jackson", ⟨10771,5019,187⟩, ⟨10791,5182,1⟩, ⟨10643,5214,0⟩⟩,
  ⟨"Jefferson", ⟨3877,3375,107⟩, ⟨3699,3626,2⟩, ⟨3877,3333,0⟩⟩,
  ⟨"Lafayette", ⟨2364,419,42⟩, ⟨2195,623,0⟩, ⟨2341,462,0⟩⟩,
  ⟨"Lake", ⟨92633,60289,2216⟩, ⟨93537,61402,15⟩, ⟨92600,59640,0⟩⟩,
  ⟨"Lee", ⟨174085,111172,4320⟩, ⟨174316,114857,41⟩, ⟨171574,111462,0⟩⟩,
  ⟨"Leon", ⟨49942,88764,1328⟩, ⟨48767,91097,34⟩, ⟨49465,86234,0⟩⟩,
  ⟨"Levy", ⟨12084,4718,287⟩, ⟨11658,5319,3⟩, ⟨12079,4832,0⟩⟩,
  ⟨"Liberty", ⟨2060,527,95⟩, ⟨2076,632,0⟩, ⟨2023,611,0⟩⟩,
  ⟨"Madison", ⟨4345,3235,45⟩, ⟨4184,3425,0⟩, ⟨4347,3169,0⟩⟩,
  ⟨"Manatee", ⟨93246,67629,2474⟩, ⟨94390,68877,28⟩, ⟨91226,69102,0⟩⟩,
  ⟨"Marion", ⟨94901,57392,2568⟩, ⟨95592,59025,44⟩, ⟨94651,57497,0⟩⟩,
  ⟨"Martin", ⟨47820,29133,770⟩, ⟨46733,30691,12⟩, ⟨47078,29285,0⟩⟩,
  ⟨"Miami-Dade", ⟨311581,478958,8485⟩, ⟨316020,485496,31⟩, ⟨305196,475943,0⟩⟩,
  ⟨"Monroe", ⟨18509,17176,448⟩, ⟨18035,18051,4⟩, ⟨17672,17428,0⟩⟩,
  ⟨"Nassau", ⟨31704,11472,390⟩, ⟨31795,11703,3⟩, ⟨31906,11064,0⟩⟩,
  ⟨"Okaloosa", ⟨59940,22408,1534⟩, ⟨60924,22902,19⟩, ⟨60650,22317,0⟩⟩,
  ⟨"Okeechobee", ⟨7730,3306,203⟩, ⟨7727,3496,1⟩, ⟨7906,3235,0⟩⟩,
  ⟨"Orange", ⟨174228,296257,5234⟩, ⟨180763,294308,70⟩, ⟨174695,288829,0⟩⟩,
  ⟨"Osceola", ⟨44627,68707,1687⟩, ⟨47898,67123,8⟩, ⟨44707,68490,0⟩⟩,
  ⟨"Palm Beach", ⟨241016,341409,4299⟩, ⟨244850,344008,36⟩, ⟨235346,340351,0⟩⟩,
  ⟨"Pasco", ⟨120753,86384,3804⟩, ⟨121212,89447,51⟩, ⟨118373,89564,0⟩⟩,
  ⟨"Pinellas", ⟨207677,220818,6799⟩, ⟨205935,228712,127⟩, ⟨200337,228217,0⟩⟩,
  ⟨"Polk", ⟨136711,104057,3645⟩, ⟨138751,105748,45⟩, ⟨134951,105643,0⟩⟩,
  ⟨"Putnam", ⟨18721,9011,392⟩, ⟨18689,9344,5⟩, ⟨18984,8811,0⟩⟩,
  ⟨"Santa Rosa", ⟨56148,18207,1212⟩, ⟨56374,19047,10⟩, ⟨56509,18354,0⟩⟩,
  ⟨"Sarasota", ⟨113211,94986,2751⟩, ⟨113585,96973,35⟩, ⟨110078,97072,0⟩⟩,
  ⟨"Seminole", ⟨96622,100197,2397⟩, ⟨97457,101504,31⟩, ⟨96039,97764,0⟩⟩,
  ⟨"St. Johns", ⟨83658,46206,1133⟩, ⟨85031,45638,12⟩, ⟨83680,44458,0⟩⟩,
  ⟨"St. Lucie", ⟨58990,63605,1443⟩, ⟨59612,63978,34⟩, ⟨59233,62566,0⟩⟩,
  ⟨"Sumter", ⟨51798,21843,755⟩, ⟨52868,21678,3⟩, ⟨51044,22154,0⟩⟩,
  ⟨"Suwannee", ⟨12234,3450,222⟩, ⟨11842,4044,2⟩, ⟨12183,3572,0⟩⟩,
  ⟨"Taylor", ⟨5942,1877,122⟩, ⟨5638,2263,0⟩, ⟨5778,2060,0⟩⟩,
  ⟨"Union", ⟨3841,972,55⟩, ⟨3650,1197,0⟩, ⟨3904,948,0⟩⟩,
  ⟨"Volusia", ⟨124819,100478,3463⟩, ⟨125762,102819,0⟩, ⟨122739,100863,0⟩⟩,
  ⟨"Wakulla", ⟨9802,4194,224⟩, ⟨9322,4868,0⟩, ⟨9535,4491,0⟩⟩,
  ⟨"Walton", ⟨22925,7019,387⟩, ⟨22776,7485,4⟩, ⟨23061,7011,0⟩⟩,
  ⟨"Washington", ⟨7017,1865,166⟩, ⟨7101,1959,0⟩, ⟨7089,1916,0⟩⟩]

def statewide (f : CountyRow → Votes) : Votes := aggregate (rows2018.map f)

def localWithin (s : Stage) (f : CountyRow → Votes) : List String :=
  (rows2018.filter (fun r => within s (snapshot (f r)))).map CountyRow.name

theorem county_count : rows2018.length = 67 := by decide

theorem governor_totals :
    statewide CountyRow.governor = ⟨4076186,4043723,100652⟩ := by decide +kernel

theorem senate_totals :
    statewide CountyRow.senate = ⟨4099505,4089472,1028⟩ := by decide +kernel

theorem agriculture_totals :
    statewide CountyRow.agriculture = ⟨4026201,4032954,0⟩ := by decide +kernel

theorem governor_screens :
    let r := snapshot (statewide CountyRow.governor)
    r = ⟨32463,8220561⟩ ∧ within .machine r = true ∧ within .manual r = false := by
  rw [governor_totals]
  decide

theorem senate_screens :
    let r := snapshot (statewide CountyRow.senate)
    r = ⟨10033,8190005⟩ ∧ within .machine r = true ∧ within .manual r = true := by
  rw [senate_totals]
  decide

/-- A real example of aggregation before thresholding. None of the county
subtotals, treated in isolation, meets even the wider 0.5 percent test. -/
theorem agriculture_no_local_machine :
    localWithin .machine CountyRow.agriculture = [] := by decide +kernel

theorem agriculture_statewide_manual :
    let r := snapshot (statewide CountyRow.agriculture)
    r = ⟨6753,8059155⟩ ∧ within .manual r = true ∧
    localWithin .machine CountyRow.agriculture = [] := by
  rw [agriculture_totals]
  exact ⟨by decide, by decide, agriculture_no_local_machine⟩

/-- The arithmetic in the three examples on page 4 of DE Guide 0010.
The two binary tests are unchanged by the guide's rounded percentages.
In the second example the raw difference against the other two candidates
combined is four. In the last example compare second and third place. -/
theorem guide_examples :
    let example₁ := snapshot ⟨9755,9845,0⟩
    let example₂ := snapshot ⟨4583,3260+1319,0⟩
    let example₃ := snapshot ⟨4075,4010,7315⟩
    within .machine example₁ = true ∧ within .manual example₁ = false ∧
    within .machine example₂ = true ∧ within .manual example₂ = true ∧
    within .machine example₃ = true ∧ within .manual example₃ = false := by
  decide

/-- Another vote elsewhere in the same contest puts a 50-vote difference
exactly at 0.5 percent. This is an arithmetic example, not historical data. -/
theorem third_candidate_boundary :
    within .machine (snapshot ⟨5024,4974,1⟩) = false ∧
    within .machine (snapshot ⟨5024,4974,2⟩) = true := by decide

/-- 0.5001 percent and 0.5000 percent display identically at two decimal
places, but fall on opposite sides of the mandatory numerical screen. -/
theorem rounding_counterexample :
    let roundHundredths := fun (g : Nat) => (10000*g + 500000) / 1000000
    roundHundredths 5000 = roundHundredths 5001 ∧
    within .machine ⟨5000,1000000⟩ = true ∧ within .machine ⟨5001,1000000⟩ = false := by
  decide

end Florida
