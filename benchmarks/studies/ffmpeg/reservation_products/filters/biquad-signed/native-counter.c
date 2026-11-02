/* Count user-space instructions in the actual exec and its dependent threads. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <linux/perf_event.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc,char **argv)
{
    int start[2];
    if(argc<2 || pipe(start)<0) return 2;
    pid_t child=fork();
    if(child<0) return 3;
    if(child==0) {
        char go;
        close(start[1]);
        if(read(start[0],&go,1)!=1) _exit(125);
        close(start[0]);
        execvp(argv[1],argv+1);
        _exit(127);
    }
    close(start[0]);
    struct perf_event_attr event={
        .type=PERF_TYPE_HARDWARE,.size=sizeof(event),.config=PERF_COUNT_HW_INSTRUCTIONS,
        .disabled=1,.inherit=1,.enable_on_exec=1,.exclude_kernel=1,.exclude_hv=1,
        .read_format=PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING,
    };
    int fd=syscall(SYS_perf_event_open,&event,child,-1,-1,PERF_FLAG_FD_CLOEXEC);
    if(fd<0) {
        int error=errno;
        close(start[1]);waitpid(child,NULL,0);
        fprintf(stderr,"vbi-pmu-unavailable errno=%d %s\n",error,strerror(error));
        return 77;
    }
    if(write(start[1],"g",1)!=1) return 4;
    close(start[1]);
    int status;
    if(waitpid(child,&status,0)!=child) return 5;
    uint64_t counters[3];
    if(read(fd,counters,sizeof(counters))!=sizeof(counters)) return 6;
    close(fd);
    fprintf(stderr,"vbi-retired %"PRIu64" %"PRIu64" %"PRIu64"\n",counters[0],counters[1],counters[2]);
    return WIFEXITED(status)?WEXITSTATUS(status):128+WTERMSIG(status);
}
