vcf_src := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vcf_public := coding_tree_unit decode_neighbour set_neighbour_available ctu_free_cus get_qPy ep_init_stat_coeff channel_range
vcf_private := $(foreach n,$(vcf_public),-Dff_vvc_$(n)=stock_ff_vvc_$(n))
vcf_bins := -Dff_vvc_sao_merge_flag_decode=sample_merge -Dff_vvc_sao_type_idx_decode=sample_type -Dff_vvc_sao_offset_abs_decode=sample_abs -Dff_vvc_sao_offset_sign_decode=sample_sign -Dff_vvc_sao_band_position_decode=sample_band -Dff_vvc_sao_eo_class_decode=sample_edge -Dff_vvc_alf_ctb_flag=sample_flag -Dff_vvc_alf_use_aps_flag=sample_aps -Dff_vvc_alf_luma_prev_filter_idx=sample_prev -Dff_vvc_alf_luma_fixed_filter_idx=sample_fixed -Dff_vvc_alf_ctb_filter_alt_idx=sample_alt -Dff_vvc_alf_ctb_cc_idc=sample_cc

vvc-ctu-filter-client: $(vcf_src) $(STOCK_SOURCE)/libavcodec/vvc/ctu.c $(SRC_PATH)/libavcodec/vvc/ctu.c $(FF_DEP_LIBS) $(wildcard ../link/libvive_vvc_ctu_filters.a)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H $(vcf_bins) -DVVC_ACTIVE_CTU='"$(SRC_PATH)/libavcodec/vvc/ctu.c"' -c "$(dir $(vcf_src))active.c" -o vvc-ctu-filter-candidate.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DVVC_STOCK_CTU='"$(STOCK_SOURCE)/libavcodec/vvc/ctu.c"' -DHAVE_AV_CONFIG_H $(vcf_private) $(vcf_bins) -c "$<" -o vvc-ctu-filter-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-ctu-filter-candidate.o vvc-ctu-filter-client.o $(FF_EXTRALIBS))
