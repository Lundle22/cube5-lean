import Cube5.NetStampRowsExpand
import Cube5.NetworkPack0

noncomputable section
namespace Cube5.Network.Batch0
open Cube5.NetStamp.Rows
set_option maxHeartbeats 80000000
set_option maxRecDepth 25000

def board0 : Board := [(plane% 4870085254472450179072),(plane% 10726859379131306018502717695066120),(plane% 15205659097327657711279386628081684746),(plane% 10726869282661038517324983795198984),(plane% 581822073557337610206857926267212642)]
theorem ready0 : Ready board0 :=
  NetStamp.Rows.certify (p := ⟨spec0,pool0,layout0⟩) works0 board0 (by decide +kernel)

def board1 : Board := [(plane% 792436405426485911426963603456),(plane% 471810839702208589611630910850990592),(plane% 38688009318669991224016896),(plane% 16384),(plane% 166802537818376551308323316086707112),(plane% 471810679850745690003111555822883146)]
theorem ready1 : Ready board1 :=
  NetStamp.Rows.certify (p := ⟨spec1,pool1,layout1⟩) works1 board1 (by decide +kernel)

def board2 : Board := [(plane% 166153519280159983376681174433268224),(plane% 166153669228105528217883641645470024),(plane% 16384),(plane% 22403382533181050218259405453641388472),(plane% 166153667990127414852725334620504290)]
theorem ready2 : Ready board2 :=
  NetStamp.Rows.certify (p := ⟨spec2,pool2,layout2⟩) works2 board2 (by decide +kernel)

def board3 : Board := [(plane% 22569536063602101480064532792501436928),(plane% 295147914112927105032),(plane% 16384),(plane% 166153667990127414852725334620504290),(plane% 166154301832956983832781043911365400)]
theorem ready3 : Ready board3 :=
  NetStamp.Rows.certify (p := ⟨spec3,pool3,layout3⟩) works3 board3 (by decide +kernel)

def board4 : Board := [(plane% 10726859379131306018502717695066120),(plane% 10058310042858552363582267392),(plane% 2658455991569843554029664303897984258),(plane% 3242873342046651474104265200833135202),(plane% 17280306210865977414421565324671320076)]
theorem ready4 : Ready board4 :=
  NetStamp.Rows.certify (p := ⟨spec4,pool4,layout4⟩) works4 board4 (by decide +kernel)

def board5 : Board := [(plane% 11141498427648200643694657546),(plane% 16384),(plane% 166154163030743437784475171193094722),(plane% 158613487746336127808476020962),(plane% 22403382562872268347995278681217437976)]
theorem ready5 : Ready board5 :=
  NetStamp.Rows.certify (p := ⟨spec5,pool5,layout5⟩) works5 board5 (by decide +kernel)

def board6 : Board := [(plane% 471810681091103580999779782617989120),(plane% 792436405426485911426963603456),(plane% 38688009319233078616391680),(plane% 166802536580436208263582391296066080),(plane% 16384),(plane% 2418156083135952091713994)]
theorem ready6 : Ready board6 :=
  NetStamp.Rows.certify (p := ⟨spec6,pool6,layout6⟩) works6 board6 (by decide +kernel)

def board7 : Board := [(plane% 802339887961837090668994887680),(plane% 19342813113834066795299328),(plane% 2391161452354414313472),(plane% 636624272639423501963896520085340160),(plane% 563087425929216),(plane% 8458504),(plane% 1237978113365158307019198720),(plane% 16384),(plane% 2417851711286852389437666)]
theorem ready7 : Ready board7 :=
  NetStamp.Rows.certify (p := ⟨spec7,pool7,layout7⟩) works7 board7 (by decide +kernel)

def board8 : Board := [(plane% 636624272639423501351406970762952704),(plane% 2391161452354414313472),(plane% 168517005700046166322355110626),(plane% 823404249516882748121321148674),(plane% 295147914113128333320),(plane% 16384)]
theorem ready8 : Ready board8 :=
  NetStamp.Rows.certify (p := ⟨spec8,pool8,layout8⟩) works8 board8 (by decide +kernel)

def board9 : Board := [(plane% 792436405426485911426963603456),(plane% 38688009318669990116720640),(plane% 167005360678890576679108716196266720),(plane% 471607856992649212584253458825084928),(plane% 2418156082572864699339210),(plane% 16384)]
theorem ready9 : Ready board9 :=
  NetStamp.Rows.certify (p := ⟨spec9,pool9,layout9⟩) works9 board9 (by decide +kernel)

def board10 : Board := [(plane% 15216351106373534020591723310059880448),(plane% 42878281591407878047678047052660736),(plane% 79228162523488633357616218114),(plane% 41539049700382699071372565499122636),(plane% 16384)]
theorem ready10 : Ready board10 :=
  NetStamp.Rows.certify (p := ⟨spec10,pool10,layout10⟩) works10 board10 (by decide +kernel)

def board11 : Board := [(plane% 22403381930286757345389584784688677442),(plane% 166153499473121715491106155625709568),(plane% 16384),(plane% 1237978113365158307029160362),(plane% 654890268523808078639187989010)]
theorem ready11 : Ready board11 :=
  NetStamp.Rows.certify (p := ⟨spec11,pool11,layout11⟩) works11 board11 (by decide +kernel)

def board12 : Board := [(plane% 1338639033841010247980518584877056),(plane% 594860256121462428372500453534204168),(plane% 653787914384097527035748417536),(plane% 10807989174706270403021804365152586),(plane% 584214526380894482321147822474498116),(plane% 16384)]
theorem ready12 : Ready board12 :=
  NetStamp.Rows.certify (p := ⟨spec12,pool12,layout12⟩) works12 board12 (by decide +kernel)

def board13 : Board := [(plane% 792436405426485911426963603456),(plane% 38688009318669990116720640),(plane% 470308515127415277447719338040393736),(plane% 16384),(plane% 2417860934667685345694154),(plane% 168304702541706669327736817550693160)]
theorem ready13 : Ready board13 :=
  NetStamp.Rows.certify (p := ⟨spec13,pool13,layout13⟩) works13 board13 (by decide +kernel)

def board14 : Board := [(plane% 595126462590352184276500443954151424),(plane% 295148617800326840320),(plane% 17592186732544),(plane% 16384),(plane% 14632420652574361422228847970483245898),(plane% 14632419890002048126449575914566128424)]
theorem ready14 : Ready board14 :=
  NetStamp.Rows.certify (p := ⟨spec14,pool14,layout14⟩) works14 board14 (by decide +kernel)

def board15 : Board := [(plane% 18705776775830896515009897239888789504),(plane% 9931565816162492874786470831992471552),(plane% 627488),(plane% 10368692332305607249618804744),(plane% 81139699095277514639780912038498)]
theorem ready15 : Ready board15 :=
  NetStamp.Rows.certify (p := ⟨spec15,pool15,layout15⟩) works15 board15 (by decide +kernel)

def board16 : Board := [(plane% 15258132305533095050737713332673839648),(plane% 841954009684211368362100391936),(plane% 39614119036064911500709462016),(plane% 16384),(plane% 166153579970694119859199560335070186)]
theorem ready16 : Ready board16 :=
  NetStamp.Rows.certify (p := ⟨spec16,pool16,layout16⟩) works16 board16 (by decide +kernel)

def board17 : Board := [(plane% 15257930077048244332254889423419736064),(plane% 1299460707480089624077553107992576),(plane% 723111725456797048839522484224),(plane% 16384),(plane% 643883563229032781413564257230)]
theorem ready17 : Ready board17 :=
  NetStamp.Rows.certify (p := ⟨spec17,pool17,layout17⟩) works17 board17 (by decide +kernel)

def board18 : Board := [(plane% 1340660783391073344174188914573312),(plane% 2383091072190912724994),(plane% 15257930669828057249105463635365199872),(plane% 16384),(plane% 14707180851799899267612754050191197000),(plane% 576460752303428292)]
theorem ready18 : Ready board18 :=
  NetStamp.Rows.certify (p := ⟨spec18,pool18,layout18⟩) works18 board18 (by decide +kernel)

def board19 : Board := [(plane% 290768624109387289204728349698556832),(plane% 14967363681423707761533829407905415616),(plane% 803577866105178208233272934408),(plane% 16384),(plane% 118842243771397456368365539330)]
theorem ready19 : Ready board19 :=
  NetStamp.Rows.certify (p := ⟨spec19,pool19,layout19⟩) works19 board19 (by decide +kernel)

end Cube5.Network.Batch0
