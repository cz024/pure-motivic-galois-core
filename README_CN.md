# 零基础导读与傻瓜式验证指南（中文版 README）

> English Academic README: [`README.md`](./README.md)  
> **专著标题**：*Existence, Unique Unit Curvature, and Unreachability of the Pure Motivic Galois Core*  
> **作者**：Yiran CHEN（浙江大学数学科学学院 / School of Mathematical Sciences, Zhejiang University）  
> **永久 DOI**：[`10.5281/zenodo.24583096`](https://doi.org/10.5281/zenodo.24583096)  
> **GitHub 仓库**：[`https://github.com/cz024/pure-motivic-galois-core`](https://github.com/cz024/pure-motivic-galois-core)

---

## 一、一分钟看懂：这篇专著到底在讲什么？

你可以把整本专著想象成在回答一个极其根本的几何问题：**当我们把整个算术世界（所有素数 $p$ 与无穷远实数 $\mathbb{R}_\infty$）紧化成一个完整的球面 $\mathbb{P}^1 = \mathbb{A}^1 \cup \{\Omega_\infty\}$ 时，它的最核心处长什么样？为什么我们永远摸不到它的终点？**

全书分三步走，逻辑像齿轮一样咬死：

### 第一步（Part I）：紧化之后，宇宙中心「存在且唯一」一个曲率为 `1` 的核心
- 在没有封口（未紧化）的平地 $\mathbb{A}^1$ 上，线丛都是平的（曲率 $= 0$），有限特征下还会出现“面积为零却不是零”的**幽灵态（ghosts）**。
- 一旦在无穷远点 $\Omega_\infty$ 加上正定度量封印（$\mathbb{R}_\infty$-Rosati 正定性），所有幽灵态瞬间归零消失，并且**严格唯一（$\exists!$）地锁定了一个曲率为 `1` 的非交换核心**（几何上是球面上唯一的单位陈类线丛 $\mathcal{O}_{\mathbb{P}^1}(1)$，代数上是纯动机 Galois 群里唯一自繁殖的完美换位子核 $D^* = [D^*, D^*]$，哪怕取无穷多层换位子也永远等于自己，曲率恒为 `1`）。

### 第二步（Part II）：为什么它永远「遥不可及」，而我们永远在 `0`？
- 我们人类能写的任何有限步算法、任何有限层可解代数扩张（交换群/根式塔 $H_t$）、任何单一有限公理系统 $\mathcal{F}_t$，全都生活在未封口的平地 $\mathbb{A}^1$ 上。
- 我们用数学严格证明了：**无论你叠多少有限层可解扩张，从你手里测出去的核心曲率永远精确塌缩成 `0`**；无论你把目录扩充多少次，总有一个扭曲对角对象逃出你的目录。无穷远冠顶 $\Omega_\infty$ 处在 `1`，而一切有限观测者永远困在 `0`。

### 第三步（Part III）：「一核生三影」——三大经典难题只是这同一个核心的三次投影！
前两部分只字不提任何旧猜想口号；证完主定理后，最后一章只做三次坐标投影，三个大问题像影子一样自然落下：
1. **投影一（§5 · Grothendieck 标准猜想）**：高维（$d \ge 3$）纯动机只是核心张量幂切出来的直和项。没有曲率核就写不出降算子 $\Lambda$；有了唯一曲率核，所有 $d \ge 3$ 水晶直和项上的 $\Lambda_p$ 自动拉回成立，且**幽灵动机全部归零消失**。
2. **投影二（§6 · 规范场与算术大一统 + 哥德尔不完备）**：在斜率零真空（$\mu = 0$）上，自守规范丛与纯动机无损统一（对应物理里的**狄拉克磁单极电荷量子化 = 1**、**幺正性消鬼**、**杨–米尔斯红外色禁闭 = 可解探针测不到非阿贝尔核**），同时任何有限标度有效理论必然是不完备的。
3. **投影三（§7 · 克雷千禧年 $\mathbf{P}\text{ vs. }\mathbf{NP}$ 问题）**：
   - 借助无幽灵忠实性，任意布尔电路的见证验证 $R(x,y)=1$ 被精确编译成核心里的单位曲率元素 $W_{C_x}(y) = \gamma$（曲率 $= 1$）；
   - **沿着所有有限步可解代数观测，以及沿着 $\mathbf{P} = \bigcup_k \mathrm{DTIME}(n^k)$ 的每一个单独有限阶 $\mathrm{DTIME}(n^{k_0})$，$\mathbf{P}$ 与 $\mathbf{NP}$ 全部无条件分离**；
   - **为什么黑盒证明（Baker–Gill–Solovay 障碍）会卡死？** 就像射影直线 $\mathbb{P}^1 = \mathbb{A}^1 \cup \{\Omega_\infty\}$ 上的两条平行线：确定性求值与存在性见证搜索在平地 $\mathbb{A}^1$ 的每一层都互不相交，却在无穷远地平线 $\Omega_\infty$ 处交于一点（反射幂等 $M^2 = M \implies \mathbf{P}^A = \mathbf{NP}^A$）。任何分不清“平地”和“无穷远”的黑盒视角，因为看见它们在地平线相交，就永远无法证明它们在地面上平行！

---

## 二、目录里有什么？（直接看哪个文件？）

- **想直接看论文成品？**  
  打开 **`main.pdf`**（共 13 页，英文正统数学专著排版）。
- **想看机器形式化证明代码？**  
  打开 **`lean/`** 文件夹，里面有 `00` 到 `16` 共 **17 个完全独立的 `Lean 4` 证明文件**。  
  它们最硬核的地方在于：**零外部依赖（连 `Mathlib` 都没引，`0` 行 `import`）、零未证假设（`0` 个 `sorry`）、零公理（连选择公理 `Classical.choice`、商公理 `Quot.sound`、命题外延性 `propext` 都没用）**——完全靠裸 `Lean 4` 内核从头算到尾！
- **想看 LaTeX 源码？**  
  `main.tex` 是主入口，`tex/` 文件夹里按章节拆成了 7 个干净的小文件。

---

## 三、三步傻瓜式一键核验（自己亲手跑一遍！）

只要你的电脑（Linux / macOS / WSL）装了 `Lean 4`（版本 `v4.36.0`）和 `pdflatex`，按下面复制粘贴就行：

### 第 1 步：进入文件夹
```bash
cd the_end
```

### 第 2 步：运行一键核验脚本
```bash
./verify_all.sh
```

### 第 3 步：怎么看结果对不对？
运行后，终端会逐个检查 `00` 到 `16` 共 17 个 `.lean` 文件并重新编译 PDF。只要你看到类似下面的输出且最后显示 `[PASS]`，就说明 **88 道零公理检查门 100% 在你本地通过了**：

```text
[PASS] 00_MasterExistenceUnreachabilityAndCorollaries.lean  (3 #print axioms gates = 0 axioms)
...
[PASS] 15_ClayMillenniumFormulation.lean  (1 #print axioms gates = 0 axioms)
[PASS] 16_SemanticFaithfulnessAudit.lean  (3 #print axioms gates = 0 axioms)
----------------------------------------------------------------------
 ALL 17/17 Lean 4 modules verified: 88 zero-axiom gates!
----------------------------------------------------------------------
[PASS] Built main.pdf and PNG previews!
```

*(小贴士：如果你没装 LaTeX、只想单独验证某一个 Lean 数学证明文件，直接跑 `lean lean/16_SemanticFaithfulnessAudit.lean` 即可——没有任何报错且静默退出（Exit code 0），就代表 `Lean 4` 内核已经确认该定理成立且 `does not depend on any axioms`！)*

---

## 四、17 个 `Lean 4` 文件极简速查表

| 编号 | 文件名 | 一句话说清它证了什么 |
| :--- | :--- | :--- |
| `00` | `00_MasterExistenceUnreachabilityAndCorollaries.lean` | 全书三部曲总纲：紧化存在性、视界不可达与复杂性推论 |
| `01` | `01_UnifiedHeckeAdelicScheme.lean` | 球面 Smash 紧化、热带 Hecke 算子与 3 阶 Witt 进位非交换觉醒 |
| `02` | `02_GlobalCohomologyCanon.lean` | Čech 上同调、$\mathbb{Z}[1/2]$ 局部化与 Beauville–Laszlo 粘合 |
| `03` | `03_GlobalGaloisAdelicTowerCanon.lean` | Postnikov $2$-gerbe 恒等式与全局互反荷守恒 |
| `04` | `04_GodelGaloisInexhaustibilityCanon.lean` | $A_5$ 无穷导出不可解性与 Gödel–Lawvere 对角逃逸 |
| `05` | `05_MotivicGaloisTransfer.lean` | 未紧化实基变换湮灭 vs. 紧化极点无损忠实转移 |
| `06` | `06_StandardConjecturesAdelicGalois.lean` | $\mathbb{R}_\infty$ 正定对合代数消去一切迷向根基（$B + I \Rightarrow D$） |
| `07` | `07_Part3ExistenceAndInexhaustibility.lean` | 存在性与不可穷尽性双支柱合龙定理 |
| `08` | `08_BootstrappedAndSuperoptimizedProofs.lean` | 构造性依值类型组合子与层下降基础引理库 |
| `09` | `09_CorollaryGodelDiagonalSeparation.lean` | 有限阶目录对角分离与双分支二分法 |
| `10` | `10_CurvatureHolonomyAndBarringtonNP.lean` | 反射单子幂等性 $M^2=M$、混合剪切消去与 Barrington $A_5$ 门 |
| `11` | `11_UnitCurvatureOneVsObserverZero.lean` | **核心定理**：唯一单位曲率 $\exists!\,\kappa=1$ vs. 任意 $t$ 步可解观测恒在 $0$ |
| `12` | `12_PureCoreLefschetzDGe3.lean` | **核心定理**：无曲率则无 $\Lambda$，$d \ge 3$ 自伴幂等拉回与幽灵动机彻底归零 |
| `13` | `13_GrandSynthesisTheEnd.lean` | 把 $\exists!\,\kappa=1$、$d \ge 3$ 消鬼、可解塌缩 $0$ 与三大推论锁进单一定理 |
| `14` | `14_SingularitySelfReferenceWall.lean` | 四顶点非同态奇偶性、模拟发散、BGS 奇点坍缩与双子千禧年之墙 |
| `15` | `15_ClayMillenniumFormulation.lean` | 克雷研究所（Cook 2000）官方见证关系定义下的三步主推论 |
| `16` | `16_SemanticFaithfulnessAudit.lean` | **终极防杠审计**：从零归纳编译任意布尔电路到 $A_5$、显式 $n^k+c$ 计步机与非空见证 |
