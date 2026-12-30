"""Small adversarial tests of the report reader. Temporary fixtures stay off the evidence path."""
import contextlib
import copy
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import clean as c


class ReportTests(unittest.TestCase):
    def setUp(self):
        self.identity = {'attempt': 'fixture', 'commit': 'test', 'run': 'unit-test'}

    def sample(self, part, folder):
        # Borrow the historical data only to exercise the parser.
        rows = [dict(module=n, src=c.SRC[n]['source'], argv=c.command(n),
                     start=c.ROWS[n]['end'], end=c.ROWS[n]['end'],
                     seconds=c.ROWS[n]['elapsed'], peak_kib=c.ROWS[n]['rss']//1024,
                     exit=0, stdout='', stderr='', objects=c.files_for([n]))
                for n in c.GROUP[part]]
        return dict(identity=self.identity, part=part, lean_release=c.ARCHIVE,
                    started=min(r['start'] for r in rows), finished=max(r['end'] for r in rows),
                    cache_restores=0, external=9117 if part in ('core','join') else 0,
                    parents={k:c.sha(folder/(k+'.json')) for k in c.predecessors(part)},
                    modules=rows, digest=c.totals(c.files_for(c.GROUP[part])))

    def test_records(self):
        data = self.sample('seed', None)
        c.verify_rows('seed', data, self.identity)
        for key, value in (('identity', {'run':'unrelated'}), ('cache_restores',1),
                           ('digest','bad'), ('modules',data['modules'][:-1]),
                           ('modules',data['modules']+[data['modules'][0]]),
                           ('modules',data['modules'][::-1])):
            with self.subTest(key=key), self.assertRaises(ValueError):
                c.verify_rows('seed',dict(data,**{key:value}),self.identity)
        for key,value in (('src','wrong'), ('exit',1), ('argv',[]), ('objects',{})):
            d=copy.deepcopy(data)
            d['modules'][0][key]=value
            with self.subTest(key=key), self.assertRaises(ValueError):
                c.verify_rows('seed',d,self.identity)

    def test_full_inventory(self):
        with tempfile.TemporaryDirectory() as td:
            folder=Path(td)
            for k in c.PARTS:
                c.put(folder/(k+'.json'),self.sample(k,folder))
            files,rows=c.check_reports(folder,self.identity)
            with mock.patch.object(c,'EVIDENCE',folder), mock.patch.dict(c.os.environ,{},clear=True), \
                 contextlib.redirect_stdout(io.StringIO()):
                c.write_report(folder,self.identity,files,rows)
                c.certify(self.identity)
                p=folder/'REPORT.md'
                p.write_text(p.read_text()+'changed')
                with self.assertRaisesRegex(ValueError, 'hash set'):
                    c.certify(self.identity)
                p=folder/'core.json'
                d=json.loads(p.read_bytes())
                d['parents']['seed']='unrelated'
                p.write_text(json.dumps(d))
                with self.assertRaisesRegex(ValueError,'changed predecessor'):
                    c.check_reports(folder,self.identity)

    def test_disk(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td)
            f=root/'module.olean'
            f.write_bytes(b'case')
            files={f.name:c.sha(f)}
            c.check_tree(root,files)
            f.write_bytes(b'altered')
            with self.assertRaises(ValueError):
                c.check_tree(root,files)
            f.unlink()
            with self.assertRaises(ValueError):
                c.check_tree(root,files)


if __name__ == '__main__':
    unittest.main(verbosity=2)
