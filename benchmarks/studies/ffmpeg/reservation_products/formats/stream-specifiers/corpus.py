"""Exercise the two FFmpeg grammars on the same registered streams."""
from itertools import product
from random import Random

def selectors():
    atoms = ['', 'v', 'V', 'a', 'd', 's', 't', 'u', '0', '1', '2', '8',
             'disp:default', 'disp:default+forced', 'disp:attached_pic', 'disp:0',
             'g:0', 'g:1', 'g:2', 'g:#17', 'g:i:41', 'p:101', 'p:102', 'p:-7',
             '#0x100', 'i:-9', 'm:language', 'm:language:eng', 'm:language:eng:US']
    unusual = [':', '?', 'g:', 'p:', 'i:', '#', 'm:', 'disp:', 'g:#0',
               'g:i:0x29', 'g: 1', 'g:08', 'g:+1', 'g:#-2', 'g:#0x11',
               'p: 101', 'p:0145', 'p:0X65', 'p:+101', 'p:-0x7',
               'm:LANGUAGE:eng', "m:'a:b':'x:y'", r'm:a\:b:x\:y', 'm:with space',
               'm:a:b:x:y', 'm:language:', 'm: language : eng ', 'u:', 'v#0x101',
               'aaa', 'ü', 'é😊', 'disp:no_such_name', 'disp:default-forced',
               'disp:0:disp:default', 'disp:default:disp:forced', 'v:V', 'a:v',
               'p:101:g:1', 'g:0:p:101', 'g:9', 'a:g:8', 'zanything']
    nums = ['0', '00', '000', '-0', '+0', '09', '0x', '0Xz', '0x0a',
            '  +017', ' -99', '0b101', '2147483647', '2147483648',
            '-2147483649', '4294967295', '9223372036854775807',
            '9223372036854775808', '-9223372036854775808',
            '-9223372036854775809', '9999999999999999999999999',
            '1?', '1:', '1:extra', '1v', '0Xa:F', '', ' +', '\t-0xF', '\r5']
    stream = list(atoms+unusual)
    stream += [p+n for p,n in product(['', 'p:', '#', 'i:', 'g:', 'g:#', 'g:i:'], nums)]
    stream += [a+sep+b for a,b,sep in product(atoms,atoms,[':', ''])]
    stream += [a+':'+b+':'+c for a,b,c in product(['a','v','p:101','g:1','g:#17','u'],
        ['a','V','p:101','g:1','g:10','disp:default','m:language','u'],['0','1','2','u','?'])]
    rng = Random(98111)
    data = atoms+unusual+nums
    stream += [''.join(rng.choice(data+[':','?']) for _ in range(rng.randrange(1,6))) for _ in range(1200)]
    return list(dict.fromkeys(stream))
