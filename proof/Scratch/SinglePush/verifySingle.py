"""Build a chosen Single-axis Lean entry point from imported source.

Use Lean 4.19.0. With the earlier Cube5 prerequisites already built, only
SPush modules are rebuilt. Pass --all for the full import closure.
"""
from pathlib import Path
import argparse,os,re,subprocess
project=Path(__file__).resolve().parents[2]
parser=argparse.ArgumentParser()
parser.add_argument('--all',action='store_true')
parser.add_argument('--list',action='store_true')
parser.add_argument('--entry',default='Cube5.SPushCutComplete')
args=parser.parse_args()
deps={}
def visit(module):
    if module in deps:return
    rel=Path(*module.split('.')).with_suffix('.lean')
    src=project/rel
    imports=[]
    for line in src.read_text(encoding='utf-8-sig').splitlines():
        if line.startswith('import Cube5.'):
            imports.extend(re.findall(r'Cube5\.\w+',line.split('--')[0]))
    for other in imports:
        if args.all or other.startswith('Cube5.SPush'):visit(other)
    deps[module]=rel
visit(args.entry)
if __name__!='__main__':pass
elif args.list:
    for src in deps.values():print(src.as_posix())
else:
    env=dict(os.environ,LEAN_PATH=str(project))
    for j,(module,src) in enumerate(deps.items(),1):
        print('checking',j,len(deps),module,flush=True)
        subprocess.run(['lean','-j1','-o',str(src.with_suffix('.olean')),str(src)],cwd=project,env=env,check=True)

