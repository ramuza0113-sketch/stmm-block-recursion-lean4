"""
Standalone Exact Rational Verification Suite (29/29 Bilinear Schemes)
Accompanying `stmm-block-recursion-lean4` (Hashimoto, 2026).
"""

from __future__ import annotations
import pathlib
import sys
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DISC_DIR = HERE / "discoveries"
sys.path.insert(0, str(HERE))

from tensors import build_tensor, verify_exact_rational


def main():
    manifest = [
        ("gg_up_3x3_F2_r17_Z.npz", "gg_up", 3, 3, 3, ""),
        ("gg_up_3x3_F3_r17_Q.npz", "gg_up", 3, 3, 3, ""),
        ("gg_up_4x4_F2_r34_Z.npz", "gg_up", 4, 4, 4, ""),
        ("gg_upc_4x4_F2_r26_Z.npz", "gg_up", 4, 4, 4, "c"),
        ("gtc_4x4_F2_r26_Z.npz", "gt", 4, 4, 4, "c"),
        ("R2_gg_upd_4x4x4_F2_r22_Z_nnz141.npz", "gg_up", 4, 4, 4, "d"),
        ("FP_gg_upc_5x5x5_F2_r54_Z_nnz749_den1.npz", "gg_up", 5, 5, 5, "c"),
        ("FP_gtc_5x5x5_F2_r54_Z_nnz673_den1.npz", "gt", 5, 5, 5, "c"),
        ("JOINT_ss_5x5_F3_r58_Q_nnz839.npz", "ss", 5, 5, 5, ""),
        ("NEW_RECORD_ss_5x5_r58_Q.npz", "ss", 5, 5, 5, ""),
        ("JOINT_uu_6x6_F2_r50_Z_nnz532.npz", "uu", 6, 6, 6, ""),
        ("PIONEER_6x6_uu_r51_Z.npz", "uu", 6, 6, 6, ""),
        ("JOINT_ut_6x6_F2_r50_Q_nnz656.npz", "ut", 6, 6, 6, ""),
        ("PIONEER_6x6_ut_r51_Q.npz", "ut", 6, 6, 6, ""),
        ("PIONEER_6x6_kt_r57_Z.npz", "kt", 6, 6, 6, ""),
        ("PIONEER_6x6_uk_r104_Q.npz", "uk", 6, 6, 6, ""),
        ("PIONEER_6x6_ul_r91_Z.npz", "ul", 6, 6, 6, ""),
        ("R2_gg_up_3x2x3_F2_r11_Z_nnz53.npz", "gg_up", 3, 2, 3, ""),
        ("R2_gt_3x2x3_F2_r11_Z_nnz53.npz", "gt", 3, 2, 3, ""),
        ("R2_gg_up_4x2x4_F2_r18_Z_nnz104.npz", "gg_up", 4, 2, 4, ""),
        ("R2_gt_4x2x4_F2_r18_Z_nnz107.npz", "gt", 4, 2, 4, ""),
        ("R2_gg_up_3x4x3_F2_r22_Z_nnz153.npz", "gg_up", 3, 4, 3, ""),
        ("R2_gt_3x4x3_F2_r22_Z_nnz141.npz", "gt", 3, 4, 3, ""),
        ("R2_gg_up_4x3x4_F2_r27_Z_nnz187.npz", "gg_up", 4, 3, 4, ""),
        ("R2_gt_4x3x4_F2_r27_Z_nnz192.npz", "gt", 4, 3, 4, ""),
        ("R2_gg_up_4x5x4_F2_r44_Z_nnz507.npz", "gg_up", 4, 5, 4, ""),
        ("R2_gt_4x5x4_F2_r44_Z_nnz475.npz", "gt", 4, 5, 4, ""),
        ("FP_gg_up_5x3x5_F2_r38_Z_nnz341_den1.npz", "gg_up", 5, 3, 5, ""),
        ("FP_gt_5x3x5_F2_r38_Z_nnz353_den1.npz", "gt", 5, 3, 5, ""),
    ]
    for idx, (fname, op, n1, n2, n3, sfx) in enumerate(manifest, 1):
        z = np.load(DISC_DIR / fname)
        _, _, _, _, T = build_tensor(op, n1, n2, n3, suffix=sfx)
        assert verify_exact_rational(z["U"], z["V"], z["W"], T), fname
    print("Bundled repo check: ALL 29/29 .npz schemes verified exact over Q.")


if __name__ == "__main__":
    main()
