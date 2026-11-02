"""Original optimized pixel instruction attribution from 53e31974f."""
import bisect
import re
import subprocess

def lines_for_pixels(link, core, work, cc, names):
    """Map instructions to the optimized generated C without changing the sampled program."""
    unit=link/"webp_pixels.c"
    obj=work/"pixels-lines.o"
    subprocess.run([cc,"-std=c11","-O3","-fPIC","-gline-tables-only","-I",core/"runtime",
                    "-c",unit,"-o",obj],check=True)
    for name,path in (("lines",obj),("product",unit.with_suffix(".o"))):
        subprocess.run(["objcopy","-O","binary","--only-section",".text",path,work/(name+".text")],check=True)
    assert (work/"lines.text").read_bytes()==(work/"product.text").read_bytes()
    rows=[]
    dump=subprocess.check_output(["readelf","--debug-dump=decodedline",obj],text=True)
    for row in dump.splitlines():
        record=re.match(r".*webp_pixels\.c\s+(\d+)\s+(0x[\da-f]+)",row)
        if record:
            rows.append((int(record[2],16),int(record[1])))
    rows.sort()
    addresses=[row[0] for row in rows]
    offsets={row[3]:int(row[0],16) for line in subprocess.check_output(["nm","-nS",obj],text=True).splitlines()
             if len(row:=line.split())==4}
    source=unit.read_text().splitlines()
    owner=None
    categories={}
    copy=False
    for line,text in enumerate(source,1):
        decl=re.match(r"static inline bool (vv_p_\d+)\(.*\) \{",text)
        if decl:
            owner=names[decl[1]]
        if owner=="webp_pixels" and "if ((*a4).len < 4" in text:
            copy=True
        if copy and "if (UINT64_C(0) < " in text:
            copy=False
        calls=(names.get(call) for call in re.findall(r"\b(vv_p_\d+)\(",text))
        if owner in ("webp_pixel_symbol","webp_symbol") or any(c in ("webp_pixel_symbol","webp_symbol") for c in calls):
            categories[line]="Huffman symbol lookup"
        elif owner=="webp_pixels" and copy:
            categories[line]="back-reference, pixel store and cache insertion"
        else:
            categories[line]="other pixel decoder"
        if text=="}" and line<len(source) and source[line]=="":
            owner=None
    def category(symbol,offset):
        index=bisect.bisect_right(addresses,offsets[symbol]+offset)-1
        return categories.get(rows[index][1],"unmapped pixel code") if index>=0 else "unmapped pixel code"
    return category


