#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t U;
typedef bool (*fn)(const unsigned char *,size_t,U,U,U,U,U*);
extern bool apng_control_value(const unsigned char*,size_t,U,U,U,U,U*);
extern bool mov_stsc_value(const unsigned char*,size_t,U,U,U,U,U*);
extern bool opus_head_value(const unsigned char*,size_t,U,U,U,U,U*);
__attribute__((noinline,noclone))
bool profile_region(fn f,const unsigned char*p,size_t n,const U args[4],U*out) {
    bool value=f(p,n,args[0],args[1],args[2],args[3],out);
    __asm__ volatile("" : "+r"(value));
    return value;
}
int main(int argc,char **argv) {
    if(argc!=4)return 2;
    fn f=strcmp(argv[1],"apng_control")==0?apng_control_value:strcmp(argv[1],"mov_stsc")==0?mov_stsc_value:opus_head_value;
    int repeats=atoi(argv[2]),calls=0;
    FILE*tape=fopen(argv[3],"r");if(!tape)return 3;
    char path[2048];size_t n;unsigned long long a[4],expected[4];
    while(fscanf(tape,"%2047s %zu %llu %llu %llu %llu %llu %llu %llu %llu",path,&n,a,a+1,a+2,a+3,
                 expected,expected+1,expected+2,expected+3)==10){
        FILE*file=fopen(path,"rb");unsigned char*p=malloc(n);
        if(!file||!p||fread(p,1,n,file)!=n||fclose(file))return 4;
        U args[]={a[0],a[1],a[2],a[3]};
        for(int i=0;i<repeats;i++){
            U out[]={UINT64_MAX,UINT64_MAX,UINT64_MAX,UINT64_MAX};
            if(!profile_region(f,p,n,args,out))return 5;
            for(int j=0;j<4;j++)if(out[j]!=expected[j])return 6;
            ++calls;
        }
        free(p);
    }
    if(!feof(tape)||fclose(tape)||!calls)return 7;
    printf("%d\n",calls);return 0;
}
