/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include <link.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/time.h>
#include <ucontext.h>

static uintptr_t base;
static size_t slots;
static _Atomic unsigned *hits, outside;
static const char *destination;

static int image(struct dl_phdr_info *info,size_t size,void *arg)
{
    if (info->dlpi_name && info->dlpi_name[0]) return 0;
    base=info->dlpi_addr;
    for (unsigned i=0;i<info->dlpi_phnum;i++) {
        const ElfW(Phdr) *ph=&info->dlpi_phdr[i];
        if (ph->p_type==PT_LOAD && ph->p_flags&PF_X)
            slots=(ph->p_vaddr+ph->p_memsz+15)/16;
    }
    return 1;
}

static void tick(int sig,siginfo_t *why,void *data)
{
    uintptr_t addr=(uintptr_t)((ucontext_t *)data)->uc_mcontext.gregs[REG_RIP];
    uintptr_t index=(addr-base)/16;
    if (index<slots) atomic_fetch_add_explicit(hits+index,1,memory_order_relaxed);
    else atomic_fetch_add_explicit(&outside,1,memory_order_relaxed);
}

__attribute__((constructor)) static void start(void)
{
    destination=getenv("VIVE_CABAC_PC_SAMPLES");
    if (!destination) return;
    dl_iterate_phdr(image,NULL);
    hits=calloc(slots,sizeof(*hits));
    if (!hits) abort();
    struct sigaction action={.sa_sigaction=tick,.sa_flags=SA_SIGINFO|SA_RESTART};
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGPROF,&action,NULL)) abort();
    struct itimerval timer={.it_interval={0,1000},.it_value={0,1000}};
    if (setitimer(ITIMER_PROF,&timer,NULL)) abort();
}

__attribute__((destructor)) static void finish(void)
{
    if (!destination) return;
    struct itimerval stop={0};
    setitimer(ITIMER_PROF,&stop,NULL);
    FILE *out=fopen(destination,"w");
    if (!out) abort();
    fprintf(out,"outside %u\n",atomic_load(&outside));
    for (size_t i=0;i<slots;i++)
        if (hits[i]) fprintf(out,"%zx %u\n",16*i,atomic_load(hits+i));
    fclose(out);
}
