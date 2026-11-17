/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavformat/url.h"

static const char *const urls[]={"","a","a/b","a:b","http://s","http://s/",
    "http://u:p@h:8/one/two?x#old","http://[::1]:9/one","http://[::1]x/","//other/new",
    "file:/root/link/leaf","file:///C:/one/two","C:\\folder\\file","\\\\server\\share\\file","/a//b/./../c/"};
static const char *const refs[]={"",".","../","../../x","../../../../x?q#f","/","./sub/../x","//authority/z",
    "?new","#frag","q#f","C:\\other\\x","D:/file/../end","http://[bad","x://u@h:2","//a//b/../c/","a/./b/..","/../.","bare\\rel"};

static int components(const char *s,const char *end)
{
    URLComponents u;
    int ret=ff_url_decompose(&u,s,end);
    if (ret<0)printf("x%d\n",ret);
    else printf("%td,%td,%td,%td,%td,%td,%td,%td\n",u.authority-s,u.userinfo-s,u.host-s,u.port-s,
                u.path-s,u.query-s,u.fragment-s,u.end-s);
    return ret;
}

int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    int bounded=!strcmp(argv[1],"bounded"),prefix=!strcmp(argv[1],"prefix");
    if (bounded||prefix) {
        for(size_t i=0;i<sizeof(urls)/sizeof(*urls);i++){
            const char *u=urls[i];
            for(size_t n=0;n<=strlen(u);n++){
                char copy[128];memcpy(copy,u,n);copy[n]=0;
                if(bounded)components(u,u+n);else components(copy,NULL);
            }
        }
        return 0;
    }
    if(!strcmp(argv[1],"page")){
        long page=sysconf(_SC_PAGESIZE);
        char *memory=mmap(NULL,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANON,-1,0);
        if(memory==MAP_FAILED||mprotect(memory+page,page,PROT_NONE))return 3;
        for(size_t i=0;i<sizeof(urls)/sizeof(*urls);i++){
            size_t n=strlen(urls[i]);char *url=memory+page-n;memcpy(url,urls[i],n);
            components(url,memory+page);
        }
        munmap(memory,2*page);
        char guard='X';if(ff_url_join(&guard,0,NULL,NULL,"host",5,NULL)||guard!='X')return 4;
        return 0;
    }
    for(size_t i=0;i<sizeof(urls)/sizeof(*urls);i++) {
        components(urls[i],NULL);
        for(size_t j=0;j<sizeof(refs)/sizeof(*refs);j++) {
            for(int dos=0;dos<=1;dos++) for(int alias=0;alias<=1;alias++) {
                for(int cap=0;cap<=65;cap=cap<16?cap+1:cap==16?31:cap==31?65:66){
                    char out[128];memset(out,0xa9,sizeof(out));strcpy(out,urls[i]);
                    const char *base=alias?out:urls[i];
                    int ret=ff_make_absolute_url2(out,cap,base,refs[j],dos);
                    if(cap>0&&strlen(out)>=(size_t)cap)return 5;
                    printf("%zu/%zu/%d/%d/%d=%d:%s\n",i,j,dos,alias,cap,ret,cap?out:"");
                }
            }
        }
    }
    const char *schemes[]={NULL,"","https"},*hosts[]={"localhost","127.0.0.1","::1","[::1]","bad:host",""};
    const int ports[]={-1,0,443,65535,2147483647};
    for(size_t s=0;s<3;s++)for(size_t h=0;h<6;h++)for(size_t p=0;p<5;p++)for(int auth=0;auth<2;auth++)for(int cap=1;cap<36;cap+=3){
        char buf[64];memset(buf,0x43,sizeof(buf));
        int n=ff_url_join(buf,cap,schemes[s],auth?"u@p":"",hosts[h],ports[p],"%s/%d","tail",9);
        if (n!=(int)strlen(buf)||buf[cap]!='C')return 6;
        printf("j%d:%s\n",n,buf);
    }
    return 0;
}
