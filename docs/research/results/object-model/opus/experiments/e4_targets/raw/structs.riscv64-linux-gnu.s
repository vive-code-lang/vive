	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_f2p2_d2p2_c2p0_zicsr2p0"
	.file	"structs.c"
	.globl	take8                           # -- Begin function take8
	.p2align	1
	.type	take8,@function
take8:                                  # @take8
# %bb.0:
	ret
.Lfunc_end0:
	.size	take8, .Lfunc_end0-take8
                                        # -- End function
	.globl	take16                          # -- Begin function take16
	.p2align	1
	.type	take16,@function
take16:                                 # @take16
# %bb.0:
	add	a0, a0, a1
	ret
.Lfunc_end1:
	.size	take16, .Lfunc_end1-take16
                                        # -- End function
	.globl	take24                          # -- Begin function take24
	.p2align	1
	.type	take24,@function
take24:                                 # @take24
# %bb.0:
	ld	a1, 0(a0)
	ld	a0, 16(a0)
	add	a0, a0, a1
	ret
.Lfunc_end2:
	.size	take24, .Lfunc_end2-take24
                                        # -- End function
	.globl	take64                          # -- Begin function take64
	.p2align	1
	.type	take64,@function
take64:                                 # @take64
# %bb.0:
	ld	a1, 0(a0)
	ld	a0, 56(a0)
	add	a0, a0, a1
	ret
.Lfunc_end3:
	.size	take64, .Lfunc_end3-take64
                                        # -- End function
	.globl	take64_cptr                     # -- Begin function take64_cptr
	.p2align	1
	.type	take64_cptr,@function
take64_cptr:                            # @take64_cptr
# %bb.0:
	ld	a1, 0(a0)
	ld	a0, 56(a0)
	add	a0, a0, a1
	ret
.Lfunc_end4:
	.size	take64_cptr, .Lfunc_end4-take64_cptr
                                        # -- End function
	.globl	make16                          # -- Begin function make16
	.p2align	1
	.type	make16,@function
make16:                                 # @make16
# %bb.0:
	addi	a1, a0, 1
	ret
.Lfunc_end5:
	.size	make16, .Lfunc_end5-make16
                                        # -- End function
	.globl	make24                          # -- Begin function make24
	.p2align	1
	.type	make24,@function
make24:                                 # @make24
# %bb.0:
	sd	a1, 0(a0)
	addi	a2, a1, 1
	sd	a2, 8(a0)
	addi	a1, a1, 2
	sd	a1, 16(a0)
	ret
.Lfunc_end6:
	.size	make24, .Lfunc_end6-make24
                                        # -- End function
	.globl	call_twice                      # -- Begin function call_twice
	.p2align	1
	.type	call_twice,@function
call_twice:                             # @call_twice
# %bb.0:
	addi	sp, sp, -144
	sd	ra, 136(sp)                     # 8-byte Folded Spill
	sd	s0, 128(sp)                     # 8-byte Folded Spill
	sd	s1, 120(sp)                     # 8-byte Folded Spill
	sd	s2, 112(sp)                     # 8-byte Folded Spill
	sd	s3, 104(sp)                     # 8-byte Folded Spill
	sd	s4, 96(sp)                      # 8-byte Folded Spill
	sd	s5, 88(sp)                      # 8-byte Folded Spill
	sd	s6, 80(sp)                      # 8-byte Folded Spill
	sd	s7, 72(sp)                      # 8-byte Folded Spill
	sd	s8, 64(sp)                      # 8-byte Folded Spill
	mv	s0, a0
	addi	s1, a0, 1
	addi	s3, a0, 2
	addi	s4, a0, 3
	addi	s5, a0, 4
	addi	s6, a0, 5
	addi	s7, a0, 6
	addi	s8, a0, 7
	sd	a0, 0(sp)
	sd	s1, 8(sp)
	sd	s3, 16(sp)
	sd	s4, 24(sp)
	sd	s5, 32(sp)
	sd	s6, 40(sp)
	sd	s7, 48(sp)
	sd	s8, 56(sp)
	mv	a0, sp
	call	opaque64
	mv	s2, a0
	sd	s0, 0(sp)
	sd	s1, 8(sp)
	sd	s3, 16(sp)
	sd	s4, 24(sp)
	sd	s5, 32(sp)
	sd	s6, 40(sp)
	sd	s7, 48(sp)
	sd	s8, 56(sp)
	mv	a0, sp
	call	opaque64
	add	a0, a0, s2
	ld	ra, 136(sp)                     # 8-byte Folded Reload
	ld	s0, 128(sp)                     # 8-byte Folded Reload
	ld	s1, 120(sp)                     # 8-byte Folded Reload
	ld	s2, 112(sp)                     # 8-byte Folded Reload
	ld	s3, 104(sp)                     # 8-byte Folded Reload
	ld	s4, 96(sp)                      # 8-byte Folded Reload
	ld	s5, 88(sp)                      # 8-byte Folded Reload
	ld	s6, 80(sp)                      # 8-byte Folded Reload
	ld	s7, 72(sp)                      # 8-byte Folded Reload
	ld	s8, 64(sp)                      # 8-byte Folded Reload
	addi	sp, sp, 144
	ret
.Lfunc_end7:
	.size	call_twice, .Lfunc_end7-call_twice
                                        # -- End function
	.ident	"clang version 18.1.8"
	.section	".note.GNU-stack","",@progbits
	.addrsig
