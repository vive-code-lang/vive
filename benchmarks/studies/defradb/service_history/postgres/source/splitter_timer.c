#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
extern size_t separator(const uint8_t*,size_t,const uint8_t*,size_t);
static uint64_t now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*1000000000ull+t.tv_nsec;}
int main(int argc,char **argv){
    unsigned kind=atoi(argv[1]),n=atoi(argv[2]), reps=atoi(argv[3]);static char data[16][9500];char *p[16];size_t len[16];const char *delim[16];
    for(unsigned k=0;k<16;k++){
        char *s=data[k]+(k&7);p[k]=s;delim[k]=(k&1)?" OR ":" AND ";
        if(kind==0){strcpy(s,"(COUNT(*) >= 3)");strcat(s,delim[k]);strcat(s,"(MAX(score) < 7)");}
        else if(kind==1||kind==2){strcpy(s,"MAX(");size_t start=strlen(s);memset(s+start,'a'+k%24,n);strcpy(s+start+n,") > 0");if(kind==2){strcat(s,delim[k]);strcat(s,"(COUNT(*) >= 2)");}}
        else if(kind==3){memset(s,'a'+k%24,n);strcpy(s+n,delim[k]);strcat(s,"value");}
        else if(kind==4){memset(s,'a'+k%24,n);s[n]=0;}
        else{strcpy(s,"(");for(unsigned j=0;j<n;j++)s[1+j]="a b "[j&3];strcpy(s+n+1,")");strcat(s,delim[k]);strcat(s,"z");}
        len[k]=strlen(s);
    }
    size_t sum=0;uint64_t start=now();
    for(unsigned i=0;i<reps;i++){unsigned k=i&15;sum+=separator((uint8_t*)p[k],len[k],(const uint8_t*)delim[k],strlen(delim[k]));}
    printf("%llu %u %zu\n",(unsigned long long)(now()-start),reps,sum);
}
