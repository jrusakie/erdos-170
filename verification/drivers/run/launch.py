"""One-way admission. No object from the predecessor project."""
from guard import *
need(not (P/'lakefile.toml').exists() and not (P/'lake-manifest.json').exists(),'Lake workspace is not empty')
shutil.copyfile(B/'lake-template.toml',P/'lakefile.toml')
r=run('lake-init',[BIN/'lake','env','/usr/bin/printenv','LEAN_PATH'],[B/'vendor'])
need((P/'lake-manifest.json').exists() and get(P/'lake-manifest.json')['packages']==[],'Lake manifest')
need((E/'lake-init.log').read_text().strip()==env([OUT,T/'lib/lean',B/'vendor'])['LEAN_PATH'],'Lake paths')
print('PATH', (E/'lake-init.log').read_text().strip(),flush=True)
