	.file	"commit.c"
	.text
	.p2align 4
	.type	w_late, @function
w_late:
	addq	%rsi, %rdi
	jc	.L3
	movq	%rdi, (%rdx)
	movl	$1, %eax
	ret
.L3:
	xorl	%eax, %eax
	ret
	.size	w_late, .-w_late
	.p2align 4
	.type	w_early, @function
w_early:
	addq	%rsi, %rdi
	movq	%rdi, (%rdx)
	setnc	%al
	ret
	.size	w_early, .-w_early
	.p2align 4
	.type	export_forwarded.constprop.0, @function
export_forwarded.constprop.0:
	movq	%rdi, %rax
	movq	%rsi, %rdi
	movq	%rdx, %rsi
	movq	%rcx, %rdx
	jmp	*%rax
	.size	export_forwarded.constprop.0, .-export_forwarded.constprop.0
	.p2align 4
	.type	export_staged.constprop.0, @function
export_staged.constprop.0:
	pushq	%rbx
	movq	%rdi, %rax
	movq	%rsi, %rdi
	movq	%rdx, %rsi
	subq	$16, %rsp
	movq	%fs:40, %rbx
	movq	%rbx, 8(%rsp)
	movq	%rcx, %rbx
	movq	%rsp, %rdx
	call	*%rax
	testb	%al, %al
	je	.L11
	movq	(%rsp), %rdx
	movq	%rdx, (%rbx)
.L11:
	movq	8(%rsp), %rdx
	subq	%fs:40, %rdx
	jne	.L18
	addq	$16, %rsp
	popq	%rbx
	ret
.L18:
	call	__stack_chk_fail@PLT
	.size	export_staged.constprop.0, .-export_staged.constprop.0
	.section	.rodata.str1.8,"aMS",@progbits,1
	.align 8
.LC0:
	.string	"%-5s %-9s %s ok=%d result=%llu\n"
	.text
	.p2align 4
	.type	show, @function
show:
	pushq	%r12
	movq	%r8, %r12
	pushq	%rbp
	movq	%rsi, %rbp
	movq	%r9, %rsi
	pushq	%rbx
	movq	%rdi, %rbx
	movq	%rdx, %rdi
	subq	$16, %rsp
	testb	%cl, %cl
	movq	%fs:40, %rdx
	movq	%rdx, 8(%rsp)
	movq	48(%rsp), %rdx
	movq	%rsp, %rcx
	movq	$57005, (%rsp)
	je	.L20
	call	export_forwarded.constprop.0
.L21:
	movq	(%rsp), %r9
	movzbl	%al, %r8d
	movq	%r12, %rcx
	xorl	%eax, %eax
	movq	%rbp, %rdx
	movq	%rbx, %rsi
	leaq	.LC0(%rip), %rdi
	call	printf@PLT
	movq	8(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L24
	addq	$16, %rsp
	popq	%rbx
	popq	%rbp
	popq	%r12
	ret
.L20:
	call	export_staged.constprop.0
	jmp	.L21
.L24:
	call	__stack_chk_fail@PLT
	.size	show, .-show
	.p2align 4
	.globl	add_carried
	.type	add_carried, @function
add_carried:
	addq	%rsi, %rdi
	jc	.L27
	movl	$1, %ecx
.L28:
	xorl	%r8d, %r8d
	movq	%rdi, %rdx
	movb	%cl, %r8b
	movl	%r8d, %eax
	ret
.L27:
	xorl	%edi, %edi
	xorl	%ecx, %ecx
	jmp	.L28
	.size	add_carried, .-add_carried
	.p2align 4
	.globl	add_wrapping
	.type	add_wrapping, @function
add_wrapping:
	leaq	(%rdi,%rsi), %rax
	ret
	.size	add_wrapping, .-add_wrapping
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC1:
	.string	"1+2"
.LC2:
	.string	"staged"
.LC3:
	.string	"late"
.LC4:
	.string	"M+1"
.LC5:
	.string	"forwarded"
.LC6:
	.string	"early"
.LC7:
	.string	"carried 1+2 ok=%d value=%llu\n"
.LC8:
	.string	"carried M+1 ok=%d value=%llu\n"
.LC9:
	.string	"wrapping M+1 = %llu\n"
	.section	.text.startup,"ax",@progbits
	.p2align 4
	.globl	main
	.type	main, @function
main:
	pushq	%r13
	movl	$1, %r9d
	leaq	.LC1(%rip), %r8
	xorl	%ecx, %ecx
	pushq	%r12
	leaq	w_late(%rip), %r12
	leaq	.LC5(%rip), %r13
	pushq	%rbp
	leaq	.LC2(%rip), %rbp
	movq	%r12, %rdx
	pushq	%rbx
	leaq	.LC3(%rip), %rbx
	movq	%rbp, %rsi
	movq	%rbx, %rdi
	subq	$16, %rsp
	pushq	$2
	call	show
	movq	%r12, %rdx
	movq	%rbp, %rsi
	movq	%rbx, %rdi
	movq	$-1, %r9
	leaq	.LC4(%rip), %r8
	xorl	%ecx, %ecx
	movq	$1, (%rsp)
	call	show
	movq	%r12, %rdx
	movq	%r13, %rsi
	movq	%rbx, %rdi
	movl	$1, %r9d
	leaq	.LC1(%rip), %r8
	movl	$1, %ecx
	movq	$2, (%rsp)
	call	show
	movq	%r12, %rdx
	movq	%r13, %rsi
	movq	%rbx, %rdi
	leaq	.LC6(%rip), %r12
	leaq	w_early(%rip), %rbx
	movl	$1, %ecx
	movq	$-1, %r9
	leaq	.LC4(%rip), %r8
	movq	$1, (%rsp)
	call	show
	movq	%rbx, %rdx
	movq	%rbp, %rsi
	movq	%r12, %rdi
	movl	$1, %r9d
	leaq	.LC1(%rip), %r8
	xorl	%ecx, %ecx
	movq	$2, (%rsp)
	call	show
	movq	%rbx, %rdx
	movq	%rbp, %rsi
	movq	%r12, %rdi
	movq	$-1, %r9
	leaq	.LC4(%rip), %r8
	xorl	%ecx, %ecx
	movq	$1, (%rsp)
	call	show
	movq	%rbx, %rdx
	movq	%r13, %rsi
	movq	%r12, %rdi
	movl	$1, %r9d
	leaq	.LC1(%rip), %r8
	movl	$1, %ecx
	movq	$2, (%rsp)
	call	show
	movq	%rbx, %rdx
	movl	$1, %ecx
	movq	%r13, %rsi
	leaq	.LC4(%rip), %r8
	movq	$-1, %r9
	movq	%r12, %rdi
	movq	$1, (%rsp)
	call	show
	movl	$2, %esi
	movl	$1, %edi
	call	add_carried
	movl	$1, %esi
	movq	$-1, %rdi
	movq	%rax, %r10
	movq	%rdx, %r11
	call	add_carried
	movzbl	%r10b, %esi
	leaq	.LC7(%rip), %rdi
	movq	%rax, %r12
	movq	%rdx, %r13
	xorl	%eax, %eax
	movq	%r11, %rdx
	call	printf@PLT
	movzbl	%r12b, %esi
	movq	%r13, %rdx
	xorl	%eax, %eax
	leaq	.LC8(%rip), %rdi
	call	printf@PLT
	movl	$1, %esi
	movq	$-1, %rdi
	call	add_wrapping
	leaq	.LC9(%rip), %rdi
	movq	%rax, %rsi
	xorl	%eax, %eax
	call	printf@PLT
	addq	$24, %rsp
	xorl	%eax, %eax
	popq	%rbx
	popq	%rbp
	popq	%r12
	popq	%r13
	ret
	.size	main, .-main
	.ident	"GCC: (GNU) 14.2.1 20240910"
	.section	.note.GNU-stack,"",@progbits
