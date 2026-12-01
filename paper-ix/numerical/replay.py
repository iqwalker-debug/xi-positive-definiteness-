"""Verify the supplement manifest, then reproduce all offline numerical data."""
from pathlib import Path
import gzip
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def hashes():
    manifest = HERE/'SHA256SUMS'
    entries = [line.split('  ',1) for line in manifest.read_text().splitlines() if line]
    names = [name for _,name in entries]
    assert len(names) == len(set(names))
    for expected,name in entries:
        assert Path(name).name == name
        assert digest(HERE/name) == expected, name
    print(f'PASS {len(entries)} supplement file hashes', flush=True)

def run(directory, name, *args):
    return subprocess.check_output([sys.executable,'-E','-s','-B',str(directory/name),*args],
                                   cwd=directory,text=True)

def main():
    hashes()
    with tempfile.TemporaryDirectory() as path:
        directory = Path(path)
        for f in HERE.glob('*.py'):
            shutil.copyfile(f,directory/f.name)
        for name in ['star_oracle_inputs.json','star_oracle_results.json']:
            shutil.copyfile(HERE/name,directory/name)
        for name in ['capacity_check','hierarchy_check','cube_check']:
            target=name+'.json'
            assert not (directory/target).exists()
            run(directory,name+'.py')
            assert json.loads((directory/target).read_text()) == json.loads((HERE/target).read_text()),name
            if name=='cube_check':
                raw='cube_scan.jsonl.gz'
                assert gzip.decompress((directory/raw).read_bytes()) == gzip.decompress((HERE/raw).read_bytes())
            print('PASS',name,'regenerated records',flush=True)
        for name,target in [('dimension_check.py','dimension_check.json'),
                            ('star_fixed_check.py','star_fixed_check.json'),
                            ('check_uniform_star.py','uniform_star_results.json')]:
            assert json.loads(run(directory,name)) == json.loads((HERE/target).read_text()),name
            print('PASS',name,'matches archived records',flush=True)
        actual=run(directory,'star_oracle.py','star_oracle_inputs.json')
        assert json.loads(actual)==json.loads((HERE/'star_oracle_results.json').read_text())
        print('PASS interval oracle recorded outputs',flush=True)
        print(run(directory,'star_oracle_controls.py').strip(),flush=True)

if __name__=='__main__':
    main()
