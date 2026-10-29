import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
const [checkout,file,prefix] = process.argv.slice(2);
const B = await import(pathToFileURL(path.resolve(checkout,'bend2/bend.ts')));
const C = await import(pathToFileURL(path.resolve(checkout,'bend2/comp.ts')));
const book = B.book_nil();
const times={};
try {
  let start=performance.now();
  await B.book_load(book,path.resolve(file),'',new Map());
  times.load_ms=performance.now()-start;
  start=performance.now(); B.book_valid(book);
  if(book.hols) throw new Error('unfinished holes');
  times.check_ms=performance.now()-start;
  start=performance.now();
  const c=C.compile_book(book); fs.writeFileSync(prefix+'.c',c);
  times.emit_c_ms=performance.now()-start;
  start=performance.now();
  const js=C.js_book(book); fs.writeFileSync(prefix+'.js',js);
  times.emit_js_ms=performance.now()-start;
  const result=B.term_show(B.term_lower(B.term_snf(book,book.tlds.main.v)));
  console.log(JSON.stringify({status:'checked-and-emitted',times,c_bytes:Buffer.byteLength(c),js_bytes:Buffer.byteLength(js),interpreter:result}));
} catch(error) {
  console.log(JSON.stringify({status:'rejected-or-failed',times,error:error?.$==='Err'?B.err_show(error):String(error)}));
  process.exitCode=2;
}
