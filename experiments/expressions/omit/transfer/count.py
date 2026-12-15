import re
from pathlib import Path
def count(parts):
    code = re.sub(r'\s+',' ', ' '.join(parts).strip()).replace(') (prove',')\n(prove').replace(') (omit',')\n(omit')+'\n'
    return len(code.encode()), len(re.findall(r'[a-zA-Z][a-zA-Z0-9]*',code))
for stem in ('ordinary','guess','pos','via','altered'):
    lines = Path(stem+'.forms').read_text().splitlines()
    i = next(i for i,l in enumerate(lines) if l.startswith('  (fn'))
    print(stem, 'total', count(lines), 'join already available', count([l for l in lines if not l.startswith('(omit join')]),'body with final close and LF', count(lines[i:]))
for line in Path('both.part').read_text().splitlines():
    print(line,count([line]))
