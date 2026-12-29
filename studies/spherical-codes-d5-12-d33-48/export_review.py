"""Write and audit the integer directions for the low-dimensional comparisons."""
import csv
import json
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

def export():
    with open('comparisons.csv',encoding='utf-8') as f:
        cases = [r for r in csv.DictReader(f) if r['kind']=='refined']
    dest = 'review_integer_directions.zip'
    with ZipFile(dest,'w') as archive:
        for r in cases:
            name=f"{r['d']}-{r['N']}.csv"
            x=json.loads(Path(r['file']).read_text())
            raw=''.join(','.join(map(str,v[1:]))+'\n' for v in x['vectors'])
            archive.writestr(ZipInfo(name),raw,compress_type=ZIP_DEFLATED)
    with ZipFile(dest) as archive:
        if archive.testzip() is not None or len(archive.namelist())!=len(cases):
            raise ValueError('archive integrity')
        for r in cases:
            name=f"{r['d']}-{r['N']}.csv"
            body=archive.read(name).decode('ascii')
            if any(len(x)>128 for line in body.splitlines() for x in line.split(',')):
                raise ValueError('token length')
            old=json.loads(Path(r['file']).read_text())
            if old['R']!=1 or [v[1:] for v in old['vectors']]!=list(
                    list(map(int,row)) for row in csv.reader(body.splitlines())):
                raise ValueError('directions')
    print('PASS',len(cases),'review files')

if __name__=='__main__':export()
