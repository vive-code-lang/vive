#include <inttypes.h>
#include <stdio.h>
#include "unit.c"

int main(void) {
    uint64_t n,first,stop,dest,index,a,b,c,d,value;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64
                 " %"SCNu64" %"SCNu64" %"SCNu64, &n,&first,&stop,&dest,&index,&a,&b,&c,&d)==9) {
        value=0;
        if (!vive_bits(n,first,stop,dest,index,a,b,c,d,&value)) return 1;
        printf("%"PRIu64"\n",value);
    }
}
