# Aritmética do METRON: leis aprendidas, provadas para qualquer largura de bits

AIDON Research · Nota técnica 2 · https://aidontech.com/research-formal-proof

O METRON, o co-processador exacto da AIDON, aprendeu leis bit a bit para a soma, a subtracção, a comparação e a multiplicação a partir de exemplos de 32 bits. Este repositório contém essas leis, congeladas, e uma prova em Lean 4. A prova mostra que, compostas como se descreve abaixo, as leis dão exactamente o resultado das operações de vectores de bits do próprio Lean, em qualquer largura.

## Verifique você mesmo

Precisa do [elan](https://github.com/leanprover/elan), o gestor de versões do Lean. A versão está fixada em `lean-toolchain`: Lean 4.35.0, só a biblioteca do núcleo, sem Mathlib e sem importações.

```
./check.sh
```

O script faz três coisas:
1. Confere os ficheiros contra o `SHA256SUMS`.
2. Pede ao Lean que verifique o `Proof.lean`, que tem de ser aceite sem `sorry` e só com os três axiomas padrão do Lean.
3. Pede ao Lean que verifique o `Control.lean`, que tem de ser recusado.

No nosso PC de secretária (AMD Ryzen 9 5900XT), o passo 2 leva cerca de 31 segundos. Também pode correr `lean Proof.lean` directamente.

## O que está provado

São os seis teoremas do fim do `Proof.lean`, no espaço de nomes `P196`. Do lado direito de cada um está uma operação da biblioteca do núcleo do Lean, escrita pelos programadores do Lean, não por nós.

| teorema | enunciado | larguras |
|---|---|---|
| `B1_soma` | `comp (L_soma x.getLsbD y.getLsbD) j = (x + y).getLsbD j` | todo o w, todo o bit j < w |
| `B2_subtracao` | `comp (L_subtracao x.getLsbD y.getLsbD) j = (x - y).getLsbD j` | todo o w, todo o bit j < w |
| `B3_cmp_bits` | `comp (L_cmp x.getLsbD y.getLsbD) j = (x - y).getLsbD j` | todo o w, todo o bit j < w |
| `B3_ult` | `cmp_32 x.getLsbD y.getLsbD (comp (L_cmp x.getLsbD y.getLsbD)) (w - 32) = x.ult y` | w ≥ 32 |
| `B3_slt` | `cmp_33 x.getLsbD y.getLsbD (comp (L_cmp x.getLsbD y.getLsbD)) (w - 32) = x.slt y` | w ≥ 32 |
| `B4_mult` | `accs (Lmult x.getLsbD y.getLsbD) w t = (x * y).getLsbD t` | todo o w, todo o bit t < w |

A multiplicação é `x * y` em `BitVec w`, isto é, módulo 2^w. A comparação, sem sinal e com sinal, está provada a partir de 32 bits.

## O que foi aprendido, o que declarámos e o que está provado

- **Aprendido.** São as leis de célula: 32 para a soma, 32 para a subtracção, 34 para a comparação e 1 024 para a multiplicação (32 etapas × 32 bits). Cada lei dá um bit da saída a partir de alguns bits das entradas e dos bits da saída já calculados abaixo dele.
  - O METRON aprendeu-as a partir de exemplos de 32 bits, e elas foram congeladas antes de a prova ser escrita.
  - No `Proof.lean` são as fórmulas XOR/AND chamadas `soma_j`, `subtracao_j`, `cmp_j` e `m_i_j`.
- **Declarado por nós.** É a forma como as leis se juntam:
  - o bit j calcula-se depois dos bits abaixo dele (`comp`);
  - a multiplicação soma um produto parcial por etapa, w etapas para a largura w (`accs`), e abaixo do bit i a etapa i copia o acumulador;
  - fora do que foi aprendido (acima do bit 31, e fora do bloco de 32 × 32 da multiplicação) reutilizam-se, deslocadas, leis aprendidas para o bit 31 (os casos `n + 32`, o `Lstage` e o `refd`).

  Ir além de 32 bits faz parte desta estrutura declarada. Não foi aprendido.
- **Provado e verificado pelo núcleo do Lean.** As leis congeladas, compostas desta forma, são iguais às operações do Lean em qualquer largura, e a comparação é-o a partir de 32 bits. O Lean também decide as 1 158 identidades de célula em que a prova assenta.

## O controlo

O `Control.lean` é a parte da soma da prova com uma única mudança numa lei aprendida: no `soma_31`, o primeiro termo `x (30 + o)` foi trocado por `s (30 + o)`. O Lean recusa-o. Um verificador que aceitasse tudo também aceitaria este ficheiro.

## Notas

- O `Proof.lean` e o `Control.lean` são idênticos byte a byte aos ficheiros da corrida de 14 de novembro de 2026, onde se chamavam `Prova196.lean` e `Controlo196.lean`. O MD5 do `Proof.lean` é `da8458eb5c31f69b03c869f6512122d9`.
- Não editámos os ficheiros para publicar, por isso os comentários estão em português e os números `§` referem-se ao nosso caderno interno do laboratório.
- O Lean mostra alguns avisos de obsolescência, como o `if_pos`. São avisos, não erros.
- Este repositório mostra as leis e a prova. Não mostra como o METRON encontra as leis.

© 2026 AIDON Technologies, Inc. Todos os direitos reservados. Publicado para que qualquer pessoa o possa verificar. Contacto: contact@aidontech.com
