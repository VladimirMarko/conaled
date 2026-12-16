from pathlib import Path
import re
import sys
here=Path(sys.argv[1])
f=Path("experiments/expressions/fresh")
for stage in ['initial','change']:
 d=here/stage
 d.mkdir(exist_ok=True)
 old=f/stage
 s=(old/'Peel.forms').read_text()
 s=s.replace('(from Elim structural structural)','(library (Lifting) (SquareKit Author structural) structural)')
 s=s.replace('(library (Starter) (Sum casesOn) sums)','(library (Lifting) (SquareKit Author extend_related) related)')
 s=re.sub(r'\(prove join_env.*?\(sums j k h\)\)\n','',s,flags=re.S)
 s=s.replace('(join_env V','(related W D Rel V')
 (d/'Peel.forms').write_text(s)
 (d/'Elim.forms').write_text((f/'initial/Elim.forms').read_text().split('(prove structural')[0])
 s=(old/'Peel.lean').read_text().replace('import Starter','import Starter\nimport Lifting')
 s=s.replace('  induction e with\n  | var x => exact .var x\n  | app s a ih =>','''  refine structural sig (fun U t => ∀ p, Gives p t (eval p t)) V e ?_ ?_ ρ
  · intro _ x _
    exact .var x
  · intro _ s a ih ρ''')
 (d/'Peel.lean').write_text(s)
