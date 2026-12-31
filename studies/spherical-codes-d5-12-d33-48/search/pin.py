"""Pin complete response bodies, without reformatting."""
import csv,datetime,email.utils,hashlib,urllib.request,sys
from pathlib import Path
root=Path('prior_art')
site='https://spherical-codes.org/'
def pin(suffix,filename):
    path=root/filename
    url=site+suffix
    with urllib.request.urlopen(url,timeout=90) as r:
        body=r.read()
        date=email.utils.parsedate_to_datetime(r.headers['Date'])
    saved=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
    if path.exists(): raise ValueError('existing pin')
    path.write_bytes(body)
    row=[filename,url,date.isoformat(),saved,hashlib.sha256(body).hexdigest(),len(body)]
    log=root/'sources.csv'
    new=not log.exists()
    with log.open('a') as f:
        w=csv.writer(f,lineterminator='\n')
        if new: w.writerow(['file','url','http_utc','saved_utc','sha256','bytes'])
        w.writerow(row)
    print(row,flush=True)
if __name__=='__main__':
    prefix=sys.argv[1] if len(sys.argv)>1 else ''
    pin('plain',prefix+'plain.txt')
    pin('',prefix+'index.html')
    if not prefix:pin('upload-code','rules.html')
