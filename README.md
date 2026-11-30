# 两个 Milnor 环面的根方向热核积分

Hossein Mohades 在 2026 年 11 月 22 日提交的预印本中，把指定根方向上的两个热核积分之差记作 `H(t)`，在开放问题 6.2 中问它是否会在正时间取零。本项目证明，**每个正时间都是零点**。两侧都取根 e₁−e₂，左侧的根位于第一个八维因子。原文定理 5.1 的证明第一步说明了这个代表元的选择。[预印本与问题原文](https://arxiv.org/html/2611.29403v1#S6)

This Lean 4 project proves that the heat-kernel arclength integrals along the chosen root geodesics on Milnor's pair of flat tori agree for every positive time. It answers the vanishing question for the function in Mohades's Open Problem 6.2.

## Lean 验证的命题

```lean
theorem MilnorHeat.open_problem_6_2 {t : ℝ} (ht : 0 < t) :
    MilnorHeat.H t = 0
```

两侧的空间格为 `D₈⁺ × D₈⁺` 和 `D₁₆⁺`。对任一格 Λ，代码从实向量中选取与 Λ 中每个向量内积皆为整数的频率 μ，构成对偶格 Λ*。采用原文式 (1) 在单位余体积下的傅里叶表示，沿根方向参数化后的实热核为

$$
k_t(0,s(e_1-e_2))=
\sum_{\mu\in\Lambda^*}e^{-4\pi^2 t\lVert\mu\rVert^2}
\cos\big(2\pi s(\mu_1-\mu_2)\big).
$$

主定理对弧长参数从 0 到 √2 作实际区间积分，其中 `s = r/√2`。这一形式化以傅里叶展开定义平坦环面热核。源码里坐标下标从 0 开始。

## 证明

1. 在一个周期内积分，只留下满足 μ₁=μ₂ 的频率。Lean 验证了高斯级数的可和性、逐项积分以及非零整数频率的余弦积分为零。
2. 对每对坐标作变换 `(a,b) ↦ (a+b,a−b)`。新坐标为整数，平方和是原平方范数的两倍。根的正交条件变成第二个新坐标等于零。剩余的格约束可以用坐标的奇偶位完整描述。
3. 两侧满足约束的奇偶模式各有七个自由位。按奇数坐标个数统计，只有重量 0、4、8、12 出现，重数依次为 1、21、99、7。Lean 验证了两侧参数化的双向性，并用内核计算逐项检查了重量 0 到 16 的全部重数。
4. 匹配两侧同重量的模式，再置换坐标并固定那个取零的位置。这给出正交频率集之间保持平方范数的双射，因此无限级数逐壳层相等。

原文定理 5.1 证明的第三步列出右格的 364 个垂直根时漏掉了 ±(e₁+e₂)，因为它们也垂直于 e₁−e₂。右侧修正后的首项重数为 366，与左侧 126 + 240 = 366 一致。整条热曲线的相等性来自上述全频率论证。[预印本第 5 节](https://arxiv.org/html/2611.29403v1#S5)

## 范围和文献

定理只量化时间，选定的是两条具体的根测地线。所有本原方向构成的未标记观测多重集是否相同，仍需比较其他方向。就数学优先权而言，Witt 的二阶 Siegel θ 恒等式给出了另一条推导路线。按 Gram 矩阵统计一个根与一个垂直格向量的有序对，再利用根轨道的传递性，即可比较每个根方向的逐层重数。本项目直接形式化了奇偶模式匹配证明。[Witt 原论文](https://doi.org/10.1007/BF02940750) · [Poor 与 Yuen 的研究，第 4 节](https://faculty.fordham.edu/poor/files/Estimates96.pdf)

## 许可与学术引用

Lean 源码和构建配置以 BSD 3-Clause 许可发布。再分发须保留版权声明、许可条款与免责声明，未经许可不得使用权利人或贡献者的名义背书。本文档的原创说明文字由发布者依法保留著作权。后续论文及学术说明的许可由各自的权利声明规定。[代码许可证](LICENSE)

本项目由 `lzq49775-lgtm` 发布，证明整理及 Lean 实现使用了 AI 辅助。学术使用请引用实际使用的版本。讨论预印本的问题或经典恒等式时，请同时引用对应文献。[软件引用信息](CITATION.cff)

The Lean sources and build configuration are released under the BSD 3-Clause License. Rights in the original explanatory prose are reserved by the publisher. Please cite the software release used in your research. [License](LICENSE) · [Citation metadata](CITATION.cff)

## 复现

环境固定为 Lean 4.19.0 和 mathlib v4.19.0。安装 elan 后，在本目录运行

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true MilnorHeat.lean
```

末条命令会打印主定理依赖的公理 `propext`、`Classical.choice`、`Quot.sound`。主定理、两个空间格、热核积分定义及全部辅助证明均随源码提供。

| 文件 | 内容 |
| --- | --- |
| `MilnorHeat.lean` | 热核、弧长积分、函数 H 与主定理 |
| `DualLattice.lean` | 空间格、实对偶、自对偶性及频率编码 |
| `LatticeCoordinates.lean` | 坐标变换、范数及根方向配对 |
| `HeatTrace.lean` | 周期积分投影、高斯级数可和性 |
| `CodeCertificate.lean`、`WeightCertificate.lean` | 七位参数化、完整重量枚举与保重匹配 |
| `ShellMatching.lean`、`HeatNotation.lean` | 同重量模式的保能量重排与公共定义 |
