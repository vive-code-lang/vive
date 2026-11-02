#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/eval.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"

typedef struct CallTrace { unsigned count[4]; } CallTrace;

static double fn_f(void *p,double x) { ++((CallTrace *)p)->count[0]; return x+2; }
static double fn_g(void *p,double x) { ++((CallTrace *)p)->count[1]; return x*3; }
static double fn_h(void *p,double x,double y) { ++((CallTrace *)p)->count[2]; return x-y; }
static double fn_j(void *p,double x,double y) { ++((CallTrace *)p)->count[3]; return x+y; }

int main(int argc,char **argv)
{
    const char *v[]={"X","Y","Z",NULL},*one[]={"f","g",NULL},*two[]={"h","j",NULL};
    double (*u[])(void *,double)={fn_f,fn_g,NULL};
    double (*b[])(void *,double,double)={fn_h,fn_j,NULL};
    double values[]={3.5,7.25,-2.0};
    AVExpr *tree=NULL;
    if(argc<3)return 2;
    int ret=av_expr_parse(&tree,argv[2],v,one,u,two,b,0,NULL);
    printf("parse %d root %d\n",ret,tree!=NULL);
    if(ret<0){ av_expr_free(tree);return 0; }
    if(!strcmp(argv[1],"invalid-arity")){
        unsigned n[4]={0,0,0,0};
        printf("selector %d\n",av_expr_count_func(tree,n,3,atoi(argv[3])));
        av_expr_free(tree);return 0;
    }
    for(int size=0;size<=3;size++)
        for(int selector=-1;selector<=2;selector++) {
            unsigned n[4]={UINT32_MAX,5,0,0x25da};
            ret=selector<0?av_expr_count_vars(tree,n,size):av_expr_count_func(tree,n,size,selector);
            printf("count %d %d %d %u %u %u %u\n",size,selector,ret,n[0],n[1],n[2],n[3]);
        }
    unsigned guard[3]={7,17,29};
    printf("refused %d %d %d %u\n",av_expr_count_vars(NULL,guard,1),av_expr_count_vars(tree,NULL,1),av_expr_count_vars(tree,guard,0),guard[0]);
    CallTrace trace={{0}};
    for(int i=0;i<3;i++) {
        values[0]+=i;
        feclearexcept(FE_ALL_EXCEPT);
        double d=av_expr_eval(tree,values,&trace);
        printf("evaluation %d %016" PRIx64 " flags=%d calls=%u,%u,%u,%u\n",i,av_double2int(d),fetestexcept(FE_ALL_EXCEPT),trace.count[0],trace.count[1],trace.count[2],trace.count[3]);
    }
    av_expr_free(tree);
    av_expr_free(NULL);
}
