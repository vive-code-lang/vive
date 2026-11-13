"""Width-aware native observer; expectations are checked by the caller."""
def observer(symbol, rows, null, width):
    lines = ['#include "expected.h"', '#include <inttypes.h>', '#include <stdio.h>',
             '#include <string.h>', 'int main(int argc,char **argv) {',
             'const bool null_only=argc==2 && strcmp(argv[1],"null-empty")==0;',
             'if(argc>2 || (argc==2 && !null_only)) return 2;']
    for row, is_null in [(r,False) for r in rows] + ([(null,True)] if null else []):
        backing = row['backing']
        values = ','.join('UINT64_C('+str(v)+')' for v in backing) or '0'
        outputs = ['r'+str(i) for i in range(width)]
        data = 'NULL' if is_null else 'backing+'+str(row['begin'])
        scalars = ['UINT64_C('+str(v)+')' for v in row['inputs']]
        position = row['span_position']
        actuals = [*scalars[:position],data,str(row['end']-row['begin']),
                   *scalars[position:],*['&'+v for v in outputs]]
        lines += ['if('+('' if is_null else '!')+'null_only) {',
                  'uint64_t backing['+str(max(1,len(backing)))+']={'+values+'};',
                  'uint64_t before[sizeof backing/sizeof backing[0]];',
                  'memcpy(before,backing,sizeof backing);',
                  *['uint64_t '+v+'=UINT64_MAX-'+str(i)+';' for i,v in enumerate(outputs)],
                  'bool ok='+symbol+'('+','.join(actuals)+');',
                  'printf("{\\"id\\":\\"'+row['id']+'\\",\\"ok\\":%s,\\"words\\":[",ok?"true":"false");']
        for i,v in enumerate(outputs):
            lines.append('if(ok) printf("'+(',' if i else '')+'%" PRIu64,'+v+');')
        lines.append('printf("],\\"raw_outputs\\":[");')
        for i,v in enumerate(outputs):
            lines.append('printf("'+(',' if i else '')+'%" PRIu64,'+v+');')
        lines += ['printf("],\\"unchanged\\":%s}\\n",memcmp(before,backing,sizeof backing)==0?"true":"false");','}']
    return '\n'.join([*lines,'return 0;','}'])+'\n'
