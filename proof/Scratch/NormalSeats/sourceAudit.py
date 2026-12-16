from pathlib import Path
import sys,re,hashlib,collections
base=Path('Cube5')
archive=Path('Scratch/NormalSeats')
seen={};dep=set();depth={}
def visit(name):
    if name in seen:return
    path=base/(name+'.lean')
    raw=path.read_bytes()
    text=raw.decode('utf8')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|set_option trustLevel)\b',text),name
    needed=re.findall(r'^import Cube5\.(\w+)',text,re.M)
    level=0
    for item in needed:
        if item.startswith('NormalSeats'):
            visit(item)
            level=max(level,depth[item]+1)
        else:
            dep.add(item)
    depth[name]=level
    seen[name]=(len(raw),hashlib.sha256(raw).hexdigest())
visit('NormalSeatsAll')
print('normal dependencies',len(seen),'bytes',sum(n for n,h in seen.values()),'depth',max(depth.values()),'direct external',sorted(dep))
unbuilt=[k for k in seen if not base.joinpath(k+'.olean').exists()]
print('unbuilt',len(unbuilt),unbuilt[:4])
print('excluded',len(list(base.glob('NormalSeats*.lean')))-len(seen))
with (archive/'sources.tsv').open('w') as out:
    for n in seen:out.write(f'{n}\t{seen[n][0]}\t{seen[n][1]}\t{depth[n]}\n')
for tag in 'DEFGHIQURSV':
    total=sum(1 for _ in (archive/(tag.lower()+'Assign.txt')).open())
    plans=0
    for p in base.glob('NormalSeats'+tag+'Batch*.lean'):
        if p.stem not in seen:continue
        plans+=p.read_text().count('theorem claim')
    print(tag,total,plans)

