/* Input-only scalar publication observer. Expected results are not present. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>
int main(int argc,char **argv) {
    if(argc!=2) return 2;
    FILE *input=fopen(argv[1],"r");
    if(!input) return 2;
    unsigned index,selector;
    uint64_t a,b;
    int fields;
    while((fields=fscanf(input,"%u %u %"SCNu64" %"SCNu64,&index,&selector,&a,&b))==4) {
        struct {volatile uint64_t before;uint64_t value;volatile uint64_t after;} out={
            UINT64_C(1234605616436508552),UINT64_C(987654321),UINT64_C(9833440827789222417)};
        bool ok;
        switch(selector) {
            /* Actual header-declared calls are inserted here. */
            default: fclose(input);return 2;
        }
        if(out.before!=UINT64_C(1234605616436508552)||out.after!=UINT64_C(9833440827789222417)) {
            fclose(input);return 5;
        }
        printf("{\"index\":%u,\"ok\":%s,\"words\":[",index,ok?"true":"false");
        if(ok) printf("%"PRIu64,out.value);
        printf("],\"raw_words\":[%"PRIu64"]}\n",out.value);
    }
    bool clean=fields==EOF && !ferror(input);
    fclose(input);
    return clean?0:2;
}
